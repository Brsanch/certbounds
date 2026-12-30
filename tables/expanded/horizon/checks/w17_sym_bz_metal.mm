// Objective-C++ ARC bridge for Apple Metal GPU BZ leaf evaluation.
// Strictly fail-closed: any device/library/buffer/command-buffer failure returns
// non-zero so the C++17 verifier never treats a GPU error as PASS.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <CommonCrypto/CommonDigest.h>
#include <dispatch/dispatch.h>
#include <mach-o/dyld.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>

#include "w17_sym_bz_metal.h"

namespace {

struct KernelParamsHost {
    uint32_t w_eff;
    uint32_t tail_k;
    uint32_t tail_n;
    uint32_t outer_k;
    uint32_t r_cols;
    uint32_t need_other;
    uint32_t n_tasks;
    uint32_t Q;
};

struct UInt4Host {
    uint32_t x, y, z, w;
};

struct UInt2Host {
    uint32_t x, y;
};

struct MetalGlobalState {
    bool initialized = false;
    id<MTLDevice> device = nil;
    id<MTLCommandQueue> queue = nil;
    id<MTLComputePipelineState> pso_q4_pref32 = nil;
    id<MTLComputePipelineState> pso_q4_64 = nil;
    id<MTLComputePipelineState> pso_q9_32 = nil;
    id<MTLComputePipelineState> pso_q9_64 = nil;
    id<MTLComputePipelineState> pso_q16_32 = nil;
    id<MTLComputePipelineState> pso_q16_64 = nil;
    id<MTLComputePipelineState> pso_q25_32 = nil;
    id<MTLComputePipelineState> pso_q49_32 = nil;
    id<MTLComputePipelineState> pso_q64_32 = nil;
};

std::mutex g_init_mu;
MetalGlobalState g_metal;

std::string resolve_metallib_path(const char* argv0) {
    uint32_t sz = 0;
    _NSGetExecutablePath(nullptr, &sz);
    if (sz > 0) {
        std::string buf(sz, '\0');
        if (_NSGetExecutablePath(&buf[0], &sz) == 0) {
            buf.resize(std::strlen(buf.c_str()));
            if (!buf.empty()) {
                return buf + ".metallib";
            }
        }
    }
    if (argv0 != nullptr && argv0[0] != '\0') {
        return std::string(argv0) + ".metallib";
    }
    return "";
}

bool verify_metallib_sha256(NSData* data) {
#ifndef W17_METALLIB_SHA256
#error "W17_METALLIB_SHA256 must be defined at compile time to bind the Metal library digest"
#endif
    const char* expected = W17_METALLIB_SHA256;
    if (expected == nullptr || std::strlen(expected) != 64u) return false;
    if (data == nil || data.length == 0u || data.length > UINT32_MAX) return false;
    unsigned char digest[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256(data.bytes, static_cast<CC_LONG>(data.length), digest);
    char hex[65];
    for (int i = 0; i < CC_SHA256_DIGEST_LENGTH; ++i) {
        std::snprintf(hex + i * 2, 3, "%02x", static_cast<unsigned>(digest[i]));
    }
    hex[64] = '\0';
    return std::memcmp(hex, expected, 64u) == 0;
}

id<MTLComputePipelineState> make_pso(id<MTLDevice> dev, id<MTLLibrary> lib, const char* name) {
    NSString* ns = [NSString stringWithUTF8String:name];
    id<MTLFunction> fn = [lib newFunctionWithName:ns];
    if (!fn) return nil;
    NSError* err = nil;
    return [dev newComputePipelineStateWithFunction:fn error:&err];
}

}  // namespace

struct W17MetalBlockCtx {
    int Q = 0;
    int p = 0;
    int k_rows = 0;
    int r_cols = 0;
    std::mutex submit_mu;

    // Field-specific generator buffers (created once per block)
    id<MTLBuffer> buf0 = nil;
    id<MTLBuffer> buf1 = nil;
    id<MTLBuffer> buf2 = nil;
    id<MTLBuffer> buf3 = nil;

    // Reusable task & output buffers (protected by submit_mu)
    id<MTLBuffer> task_buf = nil;
    size_t task_buf_cap = 0;
    id<MTLBuffer> fail_buf = nil;
};

extern "C" int w17_metal_init(const char* exe_path) {
    std::lock_guard<std::mutex> lk(g_init_mu);
    if (g_metal.initialized) return 1;
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) return 0;
        std::string lib_path = resolve_metallib_path(exe_path);
        if (lib_path.empty()) return 0;
        NSString* ns_path = [NSString stringWithUTF8String:lib_path.c_str()];
        NSData* raw_lib = [NSData dataWithContentsOfFile:ns_path options:NSDataReadingMappedIfSafe error:nil];
        if (!verify_metallib_sha256(raw_lib)) return 0;
        dispatch_data_t ddata = dispatch_data_create(
            raw_lib.bytes, raw_lib.length, dispatch_get_global_queue(QOS_CLASS_DEFAULT, 0), DISPATCH_DATA_DESTRUCTOR_DEFAULT
        );
        if (!ddata) return 0;
        NSError* err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithData:ddata error:&err];
        if (!lib) return 0;
        id<MTLCommandQueue> q = [dev newCommandQueue];
        if (!q) return 0;

        id<MTLComputePipelineState> p_q4p = make_pso(dev, lib, "bz_q4_pref32_kernel");
        id<MTLComputePipelineState> p_q4f = make_pso(dev, lib, "bz_q4_64_kernel");
        id<MTLComputePipelineState> p_q9a = make_pso(dev, lib, "bz_q9_32_kernel");
        id<MTLComputePipelineState> p_q9b = make_pso(dev, lib, "bz_q9_64_kernel");
        id<MTLComputePipelineState> p_q16a = make_pso(dev, lib, "bz_q16_32_kernel");
        id<MTLComputePipelineState> p_q16b = make_pso(dev, lib, "bz_q16_64_kernel");
        id<MTLComputePipelineState> p_q25 = make_pso(dev, lib, "bz_q25_32_kernel");
        id<MTLComputePipelineState> p_q49 = make_pso(dev, lib, "bz_q49_32_kernel");
        id<MTLComputePipelineState> p_q64 = make_pso(dev, lib, "bz_q64_32_kernel");
        if (!p_q4p || !p_q4f || !p_q9a || !p_q9b || !p_q16a || !p_q16b || !p_q25 || !p_q49 || !p_q64) {
            return 0;
        }

        g_metal.device = dev;
        g_metal.queue = q;
        g_metal.pso_q4_pref32 = p_q4p;
        g_metal.pso_q4_64 = p_q4f;
        g_metal.pso_q9_32 = p_q9a;
        g_metal.pso_q9_64 = p_q9b;
        g_metal.pso_q16_32 = p_q16a;
        g_metal.pso_q16_64 = p_q16b;
        g_metal.pso_q25_32 = p_q25;
        g_metal.pso_q49_32 = p_q49;
        g_metal.pso_q64_32 = p_q64;
        g_metal.initialized = true;
        return 1;
    }
}

extern "C" W17MetalBlockCtx* w17_metal_create_block(
    int Q,
    int p,
    int k_rows,
    int r_cols,
    const uint8_t* sr_flat,
    const uint8_t* add_tbl,
    const uint8_t* neg_tbl
) {
    if (!g_metal.initialized || sr_flat == nullptr || k_rows <= 0 || k_rows > 128 || r_cols <= 0) {
        return nullptr;
    }
    const bool ok_q =
        ((Q == 4 && p == 2 && r_cols <= 64) ||
         (Q == 9 && p == 3 && r_cols <= 64) ||
         (Q == 16 && p == 2 && r_cols <= 64) ||
         (Q == 25 && p == 5 && r_cols <= 32) ||
         (Q == 49 && p == 7 && r_cols <= 32) ||
         (Q == 64 && p == 2 && r_cols <= 32));
    if (!ok_q) return nullptr;

    @autoreleasepool {
        id<MTLDevice> dev = g_metal.device;
        W17MetalBlockCtx* ctx = new W17MetalBlockCtx();
        ctx->Q = Q;
        ctx->p = p;
        ctx->k_rows = k_rows;
        ctx->r_cols = r_cols;
        ctx->fail_buf = [dev newBufferWithLength:sizeof(uint32_t) options:MTLResourceStorageModeShared];
        if (!ctx->fail_buf) { delete ctx; return nullptr; }

        auto sr_at = [&](int r, int a, int j) -> uint8_t {
            return sr_flat[(static_cast<size_t>(r) * static_cast<size_t>(Q) + static_cast<size_t>(a)) *
                               static_cast<size_t>(r_cols) +
                           static_cast<size_t>(j)];
        };

        if (Q == 4) {
            size_t cnt = static_cast<size_t>(k_rows) * 4u;
            ctx->buf0 = [dev newBufferWithLength:cnt * sizeof(uint32_t) options:MTLResourceStorageModeShared];
            ctx->buf1 = [dev newBufferWithLength:cnt * sizeof(uint32_t) options:MTLResourceStorageModeShared];
            ctx->buf2 = [dev newBufferWithLength:cnt * sizeof(uint32_t) options:MTLResourceStorageModeShared];
            ctx->buf3 = [dev newBufferWithLength:cnt * sizeof(uint32_t) options:MTLResourceStorageModeShared];
            if (!ctx->buf0 || !ctx->buf1 || !ctx->buf2 || !ctx->buf3) { delete ctx; return nullptr; }
            uint32_t* lo0 = static_cast<uint32_t*>(ctx->buf0.contents);
            uint32_t* hi0 = static_cast<uint32_t*>(ctx->buf1.contents);
            uint32_t* lo1 = static_cast<uint32_t*>(ctx->buf2.contents);
            uint32_t* hi1 = static_cast<uint32_t*>(ctx->buf3.contents);
            std::memset(lo0, 0, cnt * sizeof(uint32_t));
            std::memset(hi0, 0, cnt * sizeof(uint32_t));
            std::memset(lo1, 0, cnt * sizeof(uint32_t));
            std::memset(hi1, 0, cnt * sizeof(uint32_t));
            for (int r = 0; r < k_rows; ++r) {
                for (int a = 1; a < 4; ++a) {
                    uint32_t l0 = 0, h0 = 0, l1 = 0, h1 = 0;
                    for (int j = 0; j < r_cols; ++j) {
                        uint8_t mv = sr_at(r, a, j);
                        if (j < 32) {
                            uint32_t bit = 1u << j;
                            if (mv & 1u) l0 |= bit;
                            if (mv & 2u) h0 |= bit;
                        } else {
                            uint32_t bit = 1u << (j - 32);
                            if (mv & 1u) l1 |= bit;
                            if (mv & 2u) h1 |= bit;
                        }
                    }
                    size_t idx = static_cast<size_t>(r) * 4u + static_cast<size_t>(a);
                    lo0[idx] = l0; hi0[idx] = h0;
                    lo1[idx] = l1; hi1[idx] = h1;
                }
            }
        } else if (Q == 9) {
            size_t cnt = static_cast<size_t>(k_rows) * 9u;
            ctx->buf0 = [dev newBufferWithLength:cnt * sizeof(UInt4Host) options:MTLResourceStorageModeShared];
            if (!ctx->buf0) { delete ctx; return nullptr; }
            UInt4Host* glo = static_cast<UInt4Host*>(ctx->buf0.contents);
            std::memset(glo, 0, cnt * sizeof(UInt4Host));
            UInt4Host* ghi = nullptr;
            if (r_cols > 32) {
                ctx->buf1 = [dev newBufferWithLength:cnt * sizeof(UInt4Host) options:MTLResourceStorageModeShared];
                if (!ctx->buf1) { delete ctx; return nullptr; }
                ghi = static_cast<UInt4Host*>(ctx->buf1.contents);
                std::memset(ghi, 0, cnt * sizeof(UInt4Host));
            }
            for (int r = 0; r < k_rows; ++r) {
                for (int a = 1; a < 9; ++a) {
                    UInt4Host vl{0, 0, 0, 0}, vh{0, 0, 0, 0};
                    for (int j = 0; j < r_cols; ++j) {
                        uint8_t mv = sr_at(r, a, j);
                        int t0 = mv % 3;
                        int t1 = mv / 3;
                        if (j < 32) {
                            uint32_t bit = 1u << j;
                            if (t0 == 1) vl.x |= bit; else if (t0 == 2) vl.y |= bit;
                            if (t1 == 1) vl.z |= bit; else if (t1 == 2) vl.w |= bit;
                        } else {
                            uint32_t bit = 1u << (j - 32);
                            if (t0 == 1) vh.x |= bit; else if (t0 == 2) vh.y |= bit;
                            if (t1 == 1) vh.z |= bit; else if (t1 == 2) vh.w |= bit;
                        }
                    }
                    size_t idx = static_cast<size_t>(r) * 9u + static_cast<size_t>(a);
                    glo[idx] = vl;
                    if (ghi != nullptr) ghi[idx] = vh;
                }
            }
        } else if (Q == 16) {
            size_t cnt = static_cast<size_t>(k_rows) * 16u;
            ctx->buf0 = [dev newBufferWithLength:cnt * sizeof(UInt4Host) options:MTLResourceStorageModeShared];
            if (!ctx->buf0) { delete ctx; return nullptr; }
            UInt4Host* glo = static_cast<UInt4Host*>(ctx->buf0.contents);
            std::memset(glo, 0, cnt * sizeof(UInt4Host));
            UInt4Host* ghi = nullptr;
            if (r_cols > 32) {
                ctx->buf1 = [dev newBufferWithLength:cnt * sizeof(UInt4Host) options:MTLResourceStorageModeShared];
                if (!ctx->buf1) { delete ctx; return nullptr; }
                ghi = static_cast<UInt4Host*>(ctx->buf1.contents);
                std::memset(ghi, 0, cnt * sizeof(UInt4Host));
            }
            for (int r = 0; r < k_rows; ++r) {
                for (int a = 1; a < 16; ++a) {
                    UInt4Host vl{0, 0, 0, 0}, vh{0, 0, 0, 0};
                    for (int j = 0; j < r_cols; ++j) {
                        uint8_t mv = sr_at(r, a, j);
                        if (j < 32) {
                            uint32_t bit = 1u << j;
                            if (mv & 1u) vl.x |= bit;
                            if (mv & 2u) vl.y |= bit;
                            if (mv & 4u) vl.z |= bit;
                            if (mv & 8u) vl.w |= bit;
                        } else {
                            uint32_t bit = 1u << (j - 32);
                            if (mv & 1u) vh.x |= bit;
                            if (mv & 2u) vh.y |= bit;
                            if (mv & 4u) vh.z |= bit;
                            if (mv & 8u) vh.w |= bit;
                        }
                    }
                    size_t idx = static_cast<size_t>(r) * 16u + static_cast<size_t>(a);
                    glo[idx] = vl;
                    if (ghi != nullptr) ghi[idx] = vh;
                }
            }
        } else if (Q == 25 || Q == 49) {
            if (add_tbl == nullptr || neg_tbl == nullptr) { delete ctx; return nullptr; }
            size_t sr_bytes = static_cast<size_t>(k_rows) * static_cast<size_t>(Q) * 32u;
            ctx->buf0 = [dev newBufferWithLength:sr_bytes options:MTLResourceStorageModeShared];
            ctx->buf1 = [dev newBufferWithBytes:add_tbl length:static_cast<size_t>(Q) * static_cast<size_t>(Q) options:MTLResourceStorageModeShared];
            ctx->buf2 = [dev newBufferWithBytes:neg_tbl length:static_cast<size_t>(Q) options:MTLResourceStorageModeShared];
            if (!ctx->buf0 || !ctx->buf1 || !ctx->buf2) { delete ctx; return nullptr; }
            uint8_t* dst = static_cast<uint8_t*>(ctx->buf0.contents);
            std::memset(dst, 0, sr_bytes);
            for (int r = 0; r < k_rows; ++r) {
                for (int a = 0; a < Q; ++a) {
                    uint8_t* row_dst = dst + (static_cast<size_t>(r) * static_cast<size_t>(Q) + static_cast<size_t>(a)) * 32u;
                    for (int j = 0; j < r_cols; ++j) row_dst[j] = sr_at(r, a, j);
                }
            }
        } else if (Q == 64) {
            size_t cnt = static_cast<size_t>(k_rows) * 64u;
            ctx->buf0 = [dev newBufferWithLength:cnt * sizeof(UInt4Host) options:MTLResourceStorageModeShared];
            ctx->buf1 = [dev newBufferWithLength:cnt * sizeof(UInt2Host) options:MTLResourceStorageModeShared];
            if (!ctx->buf0 || !ctx->buf1) { delete ctx; return nullptr; }
            UInt4Host* p03 = static_cast<UInt4Host*>(ctx->buf0.contents);
            UInt2Host* p45 = static_cast<UInt2Host*>(ctx->buf1.contents);
            std::memset(p03, 0, cnt * sizeof(UInt4Host));
            std::memset(p45, 0, cnt * sizeof(UInt2Host));
            for (int r = 0; r < k_rows; ++r) {
                for (int a = 1; a < 64; ++a) {
                    UInt4Host v03{0, 0, 0, 0};
                    UInt2Host v45{0, 0};
                    for (int j = 0; j < r_cols; ++j) {
                        uint8_t mv = sr_at(r, a, j);
                        uint32_t bit = 1u << j;
                        if (mv & 1u) v03.x |= bit;
                        if (mv & 2u) v03.y |= bit;
                        if (mv & 4u) v03.z |= bit;
                        if (mv & 8u) v03.w |= bit;
                        if (mv & 16u) v45.x |= bit;
                        if (mv & 32u) v45.y |= bit;
                    }
                    size_t idx = static_cast<size_t>(r) * 64u + static_cast<size_t>(a);
                    p03[idx] = v03;
                    p45[idx] = v45;
                }
            }
        }
        return ctx;
    }
}

extern "C" int w17_metal_eval_batch(
    W17MetalBlockCtx* ctx,
    uint32_t w_eff,
    uint32_t tail_k,
    uint32_t need_other,
    const W17MetalTask* tasks,
    uint32_t n_tasks,
    uint32_t* out_fail_wt
) {
    if (out_fail_wt == nullptr) return -1;
    *out_fail_wt = 0xFFFFFFFFu;
    if (ctx == nullptr || !g_metal.initialized) return -1;
    if (n_tasks == 0) return 0;
    if (tasks == nullptr || w_eff < 2u || w_eff > 12u || tail_k == 0u || tail_k >= w_eff) return -1;
    uint32_t outer_k = w_eff - 1u - tail_k;
    if (outer_k > 8u) return -1;
    if (ctx->Q == 4 && tail_k != 3u && tail_k != 4u) return -1;
    if ((ctx->Q == 9 || ctx->Q == 16 || ctx->Q == 25) && tail_k != 2u) return -1;
    if ((ctx->Q == 49 || ctx->Q == 64) && tail_k != 1u) return -1;

    std::lock_guard<std::mutex> lk(ctx->submit_mu);
    @autoreleasepool {
        size_t need_bytes = static_cast<size_t>(n_tasks) * sizeof(W17MetalTask);
        if (ctx->task_buf == nil || ctx->task_buf_cap < need_bytes) {
            size_t new_cap = std::max<size_t>(need_bytes, static_cast<size_t>(4096) * sizeof(W17MetalTask));
            ctx->task_buf = [g_metal.device newBufferWithLength:new_cap options:MTLResourceStorageModeShared];
            if (!ctx->task_buf) {
                ctx->task_buf_cap = 0;
                return -2;
            }
            ctx->task_buf_cap = new_cap;
        }
        std::memcpy(ctx->task_buf.contents, tasks, need_bytes);
        *static_cast<uint32_t*>(ctx->fail_buf.contents) = 0xFFFFFFFFu;

        uint32_t tail_n = 1u;
        uint32_t base_q = static_cast<uint32_t>(ctx->Q - 1);
        for (uint32_t i = 0; i < tail_k; ++i) tail_n *= base_q;

        KernelParamsHost P{
            w_eff, tail_k, tail_n, outer_k,
            static_cast<uint32_t>(ctx->r_cols), need_other, n_tasks, static_cast<uint32_t>(ctx->Q)
        };

        id<MTLCommandBuffer> cb = [g_metal.queue commandBuffer];
        if (!cb) return -3;
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        if (!enc) return -3;

        id<MTLComputePipelineState> pso = nil;
        if (ctx->Q == 4) {
            pso = (ctx->r_cols <= 32 || need_other <= 12u) ? g_metal.pso_q4_pref32 : g_metal.pso_q4_64;
            [enc setComputePipelineState:pso];
            [enc setBuffer:ctx->buf0 offset:0 atIndex:0];
            [enc setBuffer:ctx->buf1 offset:0 atIndex:1];
            [enc setBuffer:ctx->buf2 offset:0 atIndex:2];
            [enc setBuffer:ctx->buf3 offset:0 atIndex:3];
            [enc setBuffer:ctx->task_buf offset:0 atIndex:4];
            [enc setBytes:&P length:sizeof(P) atIndex:5];
            [enc setBuffer:ctx->fail_buf offset:0 atIndex:6];
        } else if (ctx->Q == 9) {
            if (ctx->r_cols <= 32) {
                pso = g_metal.pso_q9_32;
                [enc setComputePipelineState:pso];
                [enc setBuffer:ctx->buf0 offset:0 atIndex:0];
                [enc setBuffer:ctx->task_buf offset:0 atIndex:1];
                [enc setBytes:&P length:sizeof(P) atIndex:2];
                [enc setBuffer:ctx->fail_buf offset:0 atIndex:3];
            } else {
                pso = g_metal.pso_q9_64;
                [enc setComputePipelineState:pso];
                [enc setBuffer:ctx->buf0 offset:0 atIndex:0];
                [enc setBuffer:ctx->buf1 offset:0 atIndex:1];
                [enc setBuffer:ctx->task_buf offset:0 atIndex:2];
                [enc setBytes:&P length:sizeof(P) atIndex:3];
                [enc setBuffer:ctx->fail_buf offset:0 atIndex:4];
            }
        } else if (ctx->Q == 16) {
            if (ctx->r_cols <= 32) {
                pso = g_metal.pso_q16_32;
                [enc setComputePipelineState:pso];
                [enc setBuffer:ctx->buf0 offset:0 atIndex:0];
                [enc setBuffer:ctx->task_buf offset:0 atIndex:1];
                [enc setBytes:&P length:sizeof(P) atIndex:2];
                [enc setBuffer:ctx->fail_buf offset:0 atIndex:3];
            } else {
                pso = g_metal.pso_q16_64;
                [enc setComputePipelineState:pso];
                [enc setBuffer:ctx->buf0 offset:0 atIndex:0];
                [enc setBuffer:ctx->buf1 offset:0 atIndex:1];
                [enc setBuffer:ctx->task_buf offset:0 atIndex:2];
                [enc setBytes:&P length:sizeof(P) atIndex:3];
                [enc setBuffer:ctx->fail_buf offset:0 atIndex:4];
            }
        } else if (ctx->Q == 25 || ctx->Q == 49) {
            pso = (ctx->Q == 25) ? g_metal.pso_q25_32 : g_metal.pso_q49_32;
            [enc setComputePipelineState:pso];
            [enc setBuffer:ctx->buf0 offset:0 atIndex:0];
            [enc setBuffer:ctx->buf1 offset:0 atIndex:1];
            [enc setBuffer:ctx->buf2 offset:0 atIndex:2];
            [enc setBuffer:ctx->task_buf offset:0 atIndex:3];
            [enc setBytes:&P length:sizeof(P) atIndex:4];
            [enc setBuffer:ctx->fail_buf offset:0 atIndex:5];
        } else if (ctx->Q == 64) {
            pso = g_metal.pso_q64_32;
            [enc setComputePipelineState:pso];
            [enc setBuffer:ctx->buf0 offset:0 atIndex:0];
            [enc setBuffer:ctx->buf1 offset:0 atIndex:1];
            [enc setBuffer:ctx->task_buf offset:0 atIndex:2];
            [enc setBytes:&P length:sizeof(P) atIndex:3];
            [enc setBuffer:ctx->fail_buf offset:0 atIndex:4];
        } else {
            [enc endEncoding];
            return -4;
        }

        // Choose threadgroup size proportional to outer_count, clamped to [32, min(256, maxTG)].
        uint32_t max_oc = 1u;
        for (uint32_t i = 0; i < n_tasks; ++i) {
            if (tasks[i].outer_count > max_oc) max_oc = tasks[i].outer_count;
        }
        uint32_t vec_blk = ((ctx->Q == 9 || ctx->Q == 16) && ctx->r_cols > 32) ? 2u : 4u;
        uint32_t wanted = std::max<uint32_t>(32u, ((max_oc + vec_blk - 1u) / vec_blk + 31u) & ~31u);
        uint32_t cap_tg = std::min<uint32_t>(256u, static_cast<uint32_t>(pso.maxTotalThreadsPerThreadgroup));
        uint32_t tg_sz = std::min<uint32_t>(wanted, std::max<uint32_t>(32u, cap_tg));

        [enc dispatchThreadgroups:MTLSizeMake(n_tasks, 1, 1)
            threadsPerThreadgroup:MTLSizeMake(tg_sz, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];

        if (cb.status != MTLCommandBufferStatusCompleted) {
            return -5;
        }
        *out_fail_wt = *static_cast<uint32_t*>(ctx->fail_buf.contents);
        return 0;
    }
}

extern "C" void w17_metal_destroy_block(W17MetalBlockCtx* ctx) {
    if (ctx == nullptr) return;
    @autoreleasepool {
        delete ctx;
    }
}
