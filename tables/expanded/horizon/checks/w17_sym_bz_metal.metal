// Apple Metal bit-sliced exact BZ leaf kernels for Q in {4, 9, 16, 25, 49, 64}.
// Pure integer arithmetic (zero floats), bit-exact Hamming weight parity with CPU scalar.
// For every field F_Q, wt(u + v) == |{j : u_j != (-v_j)}| == popcount(OR_b (u_b ^ (-v)_b)).

#include <metal_stdlib>
using namespace metal;

struct W17MetalTask {
    uint sub0;
    uint sub1;
    uint sub2;
    uint outer_start;
    uint outer_count;
};

struct KernelParams {
    uint w_eff;
    uint tail_k;
    uint tail_n;
    uint outer_k;
    uint r_cols;
    uint need_other;
    uint n_tasks;
    uint Q;
};

inline uint get_sub(const thread W17MetalTask& tk, uint idx) {
    uint word = (idx < 4u) ? tk.sub0 : ((idx < 8u) ? tk.sub1 : tk.sub2);
    return (word >> ((idx & 3u) * 8u)) & 0xFFu;
}

// ===========================================================================
// 1. Q = 4 (F_4, char 2, 2 bit-planes): r_cols <= 32 exact OR r_cols <= 64
//    with sound 32-col prefix filter + exact 64-bit re-verification.
// ===========================================================================
kernel void bz_q4_pref32_kernel(
    device const uint* g_lo0 [[buffer(0)]],
    device const uint* g_hi0 [[buffer(1)]],
    device const uint* g_lo1 [[buffer(2)]],
    device const uint* g_hi1 [[buffer(3)]],
    device const W17MetalTask* tasks [[buffer(4)]],
    constant KernelParams& P [[buffer(5)]],
    device atomic_uint* out_fail_wt [[buffer(6)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint t_lo[81];
    threadgroup uint t_hi[81];

    const uint tail_k = P.tail_k;
    const uint tail_n = P.tail_n;
    const uint t_base = P.w_eff - tail_k;
    uint tr[4];
    for (uint j = 0u; j < tail_k; ++j) tr[j] = get_sub(tk, t_base + j);

    for (uint i = tid; i < tail_n; i += tg_size) {
        uint rem = i;
        uint lo = 0u, hi = 0u;
        for (uint j = 0u; j < tail_k; ++j) {
            uint a = 1u + (rem % 3u);
            rem /= 3u;
            uint idx = tr[j] * 4u + a;
            lo ^= g_lo0[idx];
            hi ^= g_hi0[idx];
        }
        t_lo[i] = lo;
        t_hi[i] = hi;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint base_lo0 = g_lo0[r0 * 4u + 1u];
    uint base_hi0 = g_hi0[r0 * 4u + 1u];
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 4u;
    for (uint off = tid * 4u; off < o_count; off += stride) {
        uint rem_cnt = min(4u, o_count - off);
        uint ulo[4], uhi[4];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint l = base_lo0, h = base_hi0;
            for (uint j = 0u; j < outer_k; ++j) {
                uint a = 1u + (code % 3u);
                code /= 3u;
                uint idx = orow[j] * 4u + a;
                l ^= g_lo0[idx];
                h ^= g_hi0[idx];
            }
            ulo[b] = l;
            uhi[b] = h;
        }
        for (uint b = rem_cnt; b < 4u; ++b) {
            ulo[b] = ulo[0];
            uhi[b] = uhi[0];
        }

        uint mn0 = 255u, mn1 = 255u, mn2 = 255u, mn3 = 255u;
        for (uint i = 0u; i < tail_n; ++i) {
            uint tl = t_lo[i];
            uint th = t_hi[i];
            mn0 = min(mn0, popcount((ulo[0] ^ tl) | (uhi[0] ^ th)));
            mn1 = min(mn1, popcount((ulo[1] ^ tl) | (uhi[1] ^ th)));
            mn2 = min(mn2, popcount((ulo[2] ^ tl) | (uhi[2] ^ th)));
            mn3 = min(mn3, popcount((ulo[3] ^ tl) | (uhi[3] ^ th)));
        }
        uint mn = min(min(mn0, mn1), min(mn2, mn3));
        if (mn < need) {
            if (P.r_cols <= 32u) {
                if (mn < local_min) local_min = mn;
            } else {
                uint base_lo1 = g_lo1[r0 * 4u + 1u];
                uint base_hi1 = g_hi1[r0 * 4u + 1u];
                for (uint b = 0u; b < rem_cnt; ++b) {
                    uint code = o_start + off + b;
                    uint l1 = base_lo1, h1 = base_hi1;
                    for (uint j = 0u; j < outer_k; ++j) {
                        uint a = 1u + (code % 3u);
                        code /= 3u;
                        uint idx = orow[j] * 4u + a;
                        l1 ^= g_lo1[idx];
                        h1 ^= g_hi1[idx];
                    }
                    for (uint i = 0u; i < tail_n; ++i) {
                        uint w0 = popcount((ulo[b] ^ t_lo[i]) | (uhi[b] ^ t_hi[i]));
                        if (w0 < need) {
                            uint rem = i;
                            uint fl1 = l1, fh1 = h1;
                            for (uint j = 0u; j < tail_k; ++j) {
                                uint a = 1u + (rem % 3u);
                                rem /= 3u;
                                uint idx = tr[j] * 4u + a;
                                fl1 ^= g_lo1[idx];
                                fh1 ^= g_hi1[idx];
                            }
                            uint wt_full = w0 + popcount(fl1 | fh1);
                            if (wt_full < local_min) local_min = wt_full;
                        }
                    }
                }
            }
        }
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

// Q = 4 full 64-col exact kernel (used when 33 <= r_cols <= 64 and need_other > 12)
kernel void bz_q4_64_kernel(
    device const uint* g_lo0 [[buffer(0)]],
    device const uint* g_hi0 [[buffer(1)]],
    device const uint* g_lo1 [[buffer(2)]],
    device const uint* g_hi1 [[buffer(3)]],
    device const W17MetalTask* tasks [[buffer(4)]],
    constant KernelParams& P [[buffer(5)]],
    device atomic_uint* out_fail_wt [[buffer(6)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t_all[81]; // (lo0, hi0, lo1, hi1)

    const uint tail_k = P.tail_k;
    const uint tail_n = P.tail_n;
    const uint t_base = P.w_eff - tail_k;
    uint tr[4];
    for (uint j = 0u; j < tail_k; ++j) tr[j] = get_sub(tk, t_base + j);

    for (uint i = tid; i < tail_n; i += tg_size) {
        uint rem = i;
        uint4 v = uint4(0u);
        for (uint j = 0u; j < tail_k; ++j) {
            uint a = 1u + (rem % 3u);
            rem /= 3u;
            uint idx = tr[j] * 4u + a;
            v ^= uint4(g_lo0[idx], g_hi0[idx], g_lo1[idx], g_hi1[idx]);
        }
        t_all[i] = v;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint idx0 = r0 * 4u + 1u;
    uint4 base = uint4(g_lo0[idx0], g_hi0[idx0], g_lo1[idx0], g_hi1[idx0]);
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 4u;
    for (uint off = tid * 4u; off < o_count; off += stride) {
        uint rem_cnt = min(4u, o_count - off);
        uint4 u[4];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint4 v = base;
            for (uint j = 0u; j < outer_k; ++j) {
                uint a = 1u + (code % 3u);
                code /= 3u;
                uint idx = orow[j] * 4u + a;
                v ^= uint4(g_lo0[idx], g_hi0[idx], g_lo1[idx], g_hi1[idx]);
            }
            u[b] = v;
        }
        for (uint b = rem_cnt; b < 4u; ++b) u[b] = u[0];

        uint mn0 = 255u, mn1 = 255u, mn2 = 255u, mn3 = 255u;
        for (uint i = 0u; i < tail_n; ++i) {
            uint4 tv = t_all[i];
            uint4 d0 = u[0] ^ tv;
            uint4 d1 = u[1] ^ tv;
            uint4 d2 = u[2] ^ tv;
            uint4 d3 = u[3] ^ tv;
            mn0 = min(mn0, popcount(d0.x | d0.y) + popcount(d0.z | d0.w));
            mn1 = min(mn1, popcount(d1.x | d1.y) + popcount(d1.z | d1.w));
            mn2 = min(mn2, popcount(d2.x | d2.y) + popcount(d2.z | d2.w));
            mn3 = min(mn3, popcount(d3.x | d3.y) + popcount(d3.z | d3.w));
        }
        uint mn = min(min(mn0, mn1), min(mn2, mn3));
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

// ===========================================================================
// 2. Q = 9 (F_9, p=3, 4 one-hot trit bit-planes): r_cols <= 32 & r_cols <= 64
// ===========================================================================
inline uint4 add_f9_planes(uint4 a, uint4 b) {
    uint n0 = (a.x & b.y) | (a.y & b.x);
    uint r0 = ((a.x ^ b.x) | (a.y & b.y)) & ~n0;
    uint r1 = ((a.y ^ b.y) | (a.x & b.x)) & ~n0;
    uint n1 = (a.z & b.w) | (a.w & b.z);
    uint r2 = ((a.z ^ b.z) | (a.w & b.w)) & ~n1;
    uint r3 = ((a.w ^ b.w) | (a.z & b.z)) & ~n1;
    return uint4(r0, r1, r2, r3);
}

kernel void bz_q9_32_kernel(
    device const uint4* g_lo [[buffer(0)]],
    device const W17MetalTask* tasks [[buffer(1)]],
    constant KernelParams& P [[buffer(2)]],
    device atomic_uint* out_fail_wt [[buffer(3)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t_neg[64];
    uint rA = get_sub(tk, P.w_eff - 2u);
    uint rB = get_sub(tk, P.w_eff - 1u);

    for (uint i = tid; i < 64u; i += tg_size) {
        uint a = 1u + (i >> 3u);
        uint b = 1u + (i & 7u);
        uint4 s = add_f9_planes(g_lo[rA * 9u + a], g_lo[rB * 9u + b]);
        t_neg[i] = s.yxwz; // exact negation in F_9
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint4 base = g_lo[r0 * 9u + 1u];
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 4u;
    for (uint off = tid * 4u; off < o_count; off += stride) {
        uint rem_cnt = min(4u, o_count - off);
        uint4 u[4];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint4 v = base;
            for (uint j = 0u; j < outer_k; ++j) {
                uint a = 1u + (code & 7u);
                code >>= 3u;
                v = add_f9_planes(v, g_lo[orow[j] * 9u + a]);
            }
            u[b] = v;
        }
        for (uint b = rem_cnt; b < 4u; ++b) u[b] = u[0];

        uint mn0 = 255u, mn1 = 255u, mn2 = 255u, mn3 = 255u;
        for (uint i = 0u; i < 64u; ++i) {
            uint4 tv = t_neg[i];
            uint4 d0 = u[0] ^ tv;
            uint4 d1 = u[1] ^ tv;
            uint4 d2 = u[2] ^ tv;
            uint4 d3 = u[3] ^ tv;
            mn0 = min(mn0, popcount(d0.x | d0.y | d0.z | d0.w));
            mn1 = min(mn1, popcount(d1.x | d1.y | d1.z | d1.w));
            mn2 = min(mn2, popcount(d2.x | d2.y | d2.z | d2.w));
            mn3 = min(mn3, popcount(d3.x | d3.y | d3.z | d3.w));
        }
        uint mn = min(min(mn0, mn1), min(mn2, mn3));
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

kernel void bz_q9_64_kernel(
    device const uint4* g_lo [[buffer(0)]],
    device const uint4* g_hi [[buffer(1)]],
    device const W17MetalTask* tasks [[buffer(2)]],
    constant KernelParams& P [[buffer(3)]],
    device atomic_uint* out_fail_wt [[buffer(4)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t_lo[64];
    threadgroup uint4 t_hi[64];
    uint rA = get_sub(tk, P.w_eff - 2u);
    uint rB = get_sub(tk, P.w_eff - 1u);

    for (uint i = tid; i < 64u; i += tg_size) {
        uint a = 1u + (i >> 3u);
        uint b = 1u + (i & 7u);
        t_lo[i] = add_f9_planes(g_lo[rA * 9u + a], g_lo[rB * 9u + b]).yxwz;
        t_hi[i] = add_f9_planes(g_hi[rA * 9u + a], g_hi[rB * 9u + b]).yxwz;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint4 base_lo = g_lo[r0 * 9u + 1u];
    uint4 base_hi = g_hi[r0 * 9u + 1u];
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 2u;
    for (uint off = tid * 2u; off < o_count; off += stride) {
        uint rem_cnt = min(2u, o_count - off);
        uint4 ul[2], uh[2];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint4 vl = base_lo, vh = base_hi;
            for (uint j = 0u; j < outer_k; ++j) {
                uint a = 1u + (code & 7u);
                code >>= 3u;
                vl = add_f9_planes(vl, g_lo[orow[j] * 9u + a]);
                vh = add_f9_planes(vh, g_hi[orow[j] * 9u + a]);
            }
            ul[b] = vl;
            uh[b] = vh;
        }
        if (rem_cnt < 2u) { ul[1] = ul[0]; uh[1] = uh[0]; }

        uint mn0 = 255u, mn1 = 255u;
        for (uint i = 0u; i < 64u; ++i) {
            uint4 tl = t_lo[i], th = t_hi[i];
            uint4 dl0 = ul[0] ^ tl, dh0 = uh[0] ^ th;
            uint4 dl1 = ul[1] ^ tl, dh1 = uh[1] ^ th;
            mn0 = min(mn0, popcount(dl0.x | dl0.y | dl0.z | dl0.w) + popcount(dh0.x | dh0.y | dh0.z | dh0.w));
            mn1 = min(mn1, popcount(dl1.x | dl1.y | dl1.z | dl1.w) + popcount(dh1.x | dh1.y | dh1.z | dh1.w));
        }
        uint mn = min(mn0, mn1);
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

// ===========================================================================
// 3. Q = 16 (F_16, char 2, 4 bit-planes): r_cols <= 32 & r_cols <= 64
// ===========================================================================
kernel void bz_q16_32_kernel(
    device const uint4* g_lo [[buffer(0)]],
    device const W17MetalTask* tasks [[buffer(1)]],
    constant KernelParams& P [[buffer(2)]],
    device atomic_uint* out_fail_wt [[buffer(3)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t_full[225];
    uint rA = get_sub(tk, P.w_eff - 2u);
    uint rB = get_sub(tk, P.w_eff - 1u);

    for (uint i = tid; i < 225u; i += tg_size) {
        uint a = 1u + (i / 15u);
        uint b = 1u + (i % 15u);
        t_full[i] = g_lo[rA * 16u + a] ^ g_lo[rB * 16u + b];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint4 base = g_lo[r0 * 16u + 1u];
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 4u;
    for (uint off = tid * 4u; off < o_count; off += stride) {
        uint rem_cnt = min(4u, o_count - off);
        uint4 u[4];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint4 v = base;
            for (uint j = 0u; j < outer_k; ++j) {
                uint a = 1u + (code % 15u);
                code /= 15u;
                v ^= g_lo[orow[j] * 16u + a];
            }
            u[b] = v;
        }
        for (uint b = rem_cnt; b < 4u; ++b) u[b] = u[0];

        uint mn0 = 255u, mn1 = 255u, mn2 = 255u, mn3 = 255u;
        for (uint i = 0u; i < 225u; ++i) {
            uint4 tv = t_full[i];
            uint4 d0 = u[0] ^ tv;
            uint4 d1 = u[1] ^ tv;
            uint4 d2 = u[2] ^ tv;
            uint4 d3 = u[3] ^ tv;
            mn0 = min(mn0, popcount(d0.x | d0.y | d0.z | d0.w));
            mn1 = min(mn1, popcount(d1.x | d1.y | d1.z | d1.w));
            mn2 = min(mn2, popcount(d2.x | d2.y | d2.z | d2.w));
            mn3 = min(mn3, popcount(d3.x | d3.y | d3.z | d3.w));
        }
        uint mn = min(min(mn0, mn1), min(mn2, mn3));
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

kernel void bz_q16_64_kernel(
    device const uint4* g_lo [[buffer(0)]],
    device const uint4* g_hi [[buffer(1)]],
    device const W17MetalTask* tasks [[buffer(2)]],
    constant KernelParams& P [[buffer(3)]],
    device atomic_uint* out_fail_wt [[buffer(4)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t_lo[225];
    threadgroup uint4 t_hi[225];
    uint rA = get_sub(tk, P.w_eff - 2u);
    uint rB = get_sub(tk, P.w_eff - 1u);

    for (uint i = tid; i < 225u; i += tg_size) {
        uint a = 1u + (i / 15u);
        uint b = 1u + (i % 15u);
        t_lo[i] = g_lo[rA * 16u + a] ^ g_lo[rB * 16u + b];
        t_hi[i] = g_hi[rA * 16u + a] ^ g_hi[rB * 16u + b];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint4 base_lo = g_lo[r0 * 16u + 1u];
    uint4 base_hi = g_hi[r0 * 16u + 1u];
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 2u;
    for (uint off = tid * 2u; off < o_count; off += stride) {
        uint rem_cnt = min(2u, o_count - off);
        uint4 ul[2], uh[2];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint4 vl = base_lo, vh = base_hi;
            for (uint j = 0u; j < outer_k; ++j) {
                uint a = 1u + (code % 15u);
                code /= 15u;
                vl ^= g_lo[orow[j] * 16u + a];
                vh ^= g_hi[orow[j] * 16u + a];
            }
            ul[b] = vl;
            uh[b] = vh;
        }
        if (rem_cnt < 2u) { ul[1] = ul[0]; uh[1] = uh[0]; }

        uint mn0 = 255u, mn1 = 255u;
        for (uint i = 0u; i < 225u; ++i) {
            uint4 tl = t_lo[i], th = t_hi[i];
            uint4 dl0 = ul[0] ^ tl, dh0 = uh[0] ^ th;
            uint4 dl1 = ul[1] ^ tl, dh1 = uh[1] ^ th;
            mn0 = min(mn0, popcount(dl0.x | dl0.y | dl0.z | dl0.w) + popcount(dh0.x | dh0.y | dh0.z | dh0.w));
            mn1 = min(mn1, popcount(dl1.x | dl1.y | dl1.z | dl1.w) + popcount(dh1.x | dh1.y | dh1.z | dh1.w));
        }
        uint mn = min(mn0, mn1);
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

// ===========================================================================
// 4. Q = 25 (F_25, p=5, 5 bit-planes, tail_k=2 => 576 entries, 11.5 KB SRAM)
// ===========================================================================
kernel void bz_q25_32_kernel(
    device const uchar* sr_bytes [[buffer(0)]],   // [k_rows * 25 * 32]
    constant uchar* add_tbl [[buffer(1)]],        // [25 * 25]
    constant uchar* neg_tbl [[buffer(2)]],        // [25]
    device const W17MetalTask* tasks [[buffer(3)]],
    constant KernelParams& P [[buffer(4)]],
    device atomic_uint* out_fail_wt [[buffer(5)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t03[576];
    threadgroup uint t4[576];

    const uint r_cols = P.r_cols;
    uint rA = get_sub(tk, P.w_eff - 2u);
    uint rB = get_sub(tk, P.w_eff - 1u);

    for (uint i = tid; i < 576u; i += tg_size) {
        uint a = 1u + (i / 24u);
        uint b = 1u + (i % 24u);
        uint offA = (rA * 25u + a) * 32u;
        uint offB = (rB * 25u + b) * 32u;
        uint p0 = 0u, p1 = 0u, p2 = 0u, p3 = 0u, p4 = 0u;
        for (uint j = 0u; j < r_cols; ++j) {
            uint sv = uint(add_tbl[uint(sr_bytes[offA + j]) * 25u + uint(sr_bytes[offB + j])]);
            uint nv = uint(neg_tbl[sv]);
            uint bit = 1u << j;
            if (nv & 1u) p0 |= bit;
            if (nv & 2u) p1 |= bit;
            if (nv & 4u) p2 |= bit;
            if (nv & 8u) p3 |= bit;
            if (nv & 16u) p4 |= bit;
        }
        t03[i] = uint4(p0, p1, p2, p3);
        t4[i] = p4;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint off0 = (r0 * 25u + 1u) * 32u;
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 4u;
    for (uint off = tid * 4u; off < o_count; off += stride) {
        uint rem_cnt = min(4u, o_count - off);
        uint4 u03[4];
        uint u4[4];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint ocoeff[8];
            for (uint j = 0u; j < outer_k; ++j) {
                ocoeff[j] = 1u + (code % 24u);
                code /= 24u;
            }
            uint p0 = 0u, p1 = 0u, p2 = 0u, p3 = 0u, p4 = 0u;
            for (uint c = 0u; c < r_cols; ++c) {
                uint v = uint(sr_bytes[off0 + c]);
                for (uint j = 0u; j < outer_k; ++j) {
                    uint vv = uint(sr_bytes[(orow[j] * 25u + ocoeff[j]) * 32u + c]);
                    v = uint(add_tbl[v * 25u + vv]);
                }
                uint bit = 1u << c;
                if (v & 1u) p0 |= bit;
                if (v & 2u) p1 |= bit;
                if (v & 4u) p2 |= bit;
                if (v & 8u) p3 |= bit;
                if (v & 16u) p4 |= bit;
            }
            u03[b] = uint4(p0, p1, p2, p3);
            u4[b] = p4;
        }
        for (uint b = rem_cnt; b < 4u; ++b) {
            u03[b] = u03[0];
            u4[b] = u4[0];
        }

        uint mn0 = 255u, mn1 = 255u, mn2 = 255u, mn3 = 255u;
        for (uint i = 0u; i < 576u; ++i) {
            uint4 tv = t03[i];
            uint tv4 = t4[i];
            uint4 d0 = u03[0] ^ tv;
            uint4 d1 = u03[1] ^ tv;
            uint4 d2 = u03[2] ^ tv;
            uint4 d3 = u03[3] ^ tv;
            mn0 = min(mn0, popcount(d0.x | d0.y | d0.z | d0.w | (u4[0] ^ tv4)));
            mn1 = min(mn1, popcount(d1.x | d1.y | d1.z | d1.w | (u4[1] ^ tv4)));
            mn2 = min(mn2, popcount(d2.x | d2.y | d2.z | d2.w | (u4[2] ^ tv4)));
            mn3 = min(mn3, popcount(d3.x | d3.y | d3.z | d3.w | (u4[3] ^ tv4)));
        }
        uint mn = min(min(mn0, mn1), min(mn2, mn3));
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

// ===========================================================================
// 5. Q = 49 (F_49, p=7, 6 bit-planes, tail_k=1 => 48 entries, 1.15 KB SRAM)
// ===========================================================================
kernel void bz_q49_32_kernel(
    device const uchar* sr_bytes [[buffer(0)]],   // [k_rows * 49 * 32]
    constant uchar* add_tbl [[buffer(1)]],        // [49 * 49]
    constant uchar* neg_tbl [[buffer(2)]],        // [49]
    device const W17MetalTask* tasks [[buffer(3)]],
    constant KernelParams& P [[buffer(4)]],
    device atomic_uint* out_fail_wt [[buffer(5)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t03[48];
    threadgroup uint2 t45[48];

    const uint r_cols = P.r_cols;
    uint rLast = get_sub(tk, P.w_eff - 1u);

    for (uint i = tid; i < 48u; i += tg_size) {
        uint offL = (rLast * 49u + (i + 1u)) * 32u;
        uint p0 = 0u, p1 = 0u, p2 = 0u, p3 = 0u, p4 = 0u, p5 = 0u;
        for (uint j = 0u; j < r_cols; ++j) {
            uint nv = uint(neg_tbl[uint(sr_bytes[offL + j])]);
            uint bit = 1u << j;
            if (nv & 1u) p0 |= bit;
            if (nv & 2u) p1 |= bit;
            if (nv & 4u) p2 |= bit;
            if (nv & 8u) p3 |= bit;
            if (nv & 16u) p4 |= bit;
            if (nv & 32u) p5 |= bit;
        }
        t03[i] = uint4(p0, p1, p2, p3);
        t45[i] = uint2(p4, p5);
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint off0 = (r0 * 49u + 1u) * 32u;
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 4u;
    for (uint off = tid * 4u; off < o_count; off += stride) {
        uint rem_cnt = min(4u, o_count - off);
        uint4 u03[4];
        uint2 u45[4];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint ocoeff[8];
            for (uint j = 0u; j < outer_k; ++j) {
                ocoeff[j] = 1u + (code % 48u);
                code /= 48u;
            }
            uint p0 = 0u, p1 = 0u, p2 = 0u, p3 = 0u, p4 = 0u, p5 = 0u;
            for (uint c = 0u; c < r_cols; ++c) {
                uint v = uint(sr_bytes[off0 + c]);
                for (uint j = 0u; j < outer_k; ++j) {
                    uint vv = uint(sr_bytes[(orow[j] * 49u + ocoeff[j]) * 32u + c]);
                    v = uint(add_tbl[v * 49u + vv]);
                }
                uint bit = 1u << c;
                if (v & 1u) p0 |= bit;
                if (v & 2u) p1 |= bit;
                if (v & 4u) p2 |= bit;
                if (v & 8u) p3 |= bit;
                if (v & 16u) p4 |= bit;
                if (v & 32u) p5 |= bit;
            }
            u03[b] = uint4(p0, p1, p2, p3);
            u45[b] = uint2(p4, p5);
        }
        for (uint b = rem_cnt; b < 4u; ++b) {
            u03[b] = u03[0];
            u45[b] = u45[0];
        }

        uint mn0 = 255u, mn1 = 255u, mn2 = 255u, mn3 = 255u;
        for (uint i = 0u; i < 48u; ++i) {
            uint4 tv0 = t03[i];
            uint2 tv1 = t45[i];
            uint4 d0 = u03[0] ^ tv0; uint2 e0 = u45[0] ^ tv1;
            uint4 d1 = u03[1] ^ tv0; uint2 e1 = u45[1] ^ tv1;
            uint4 d2 = u03[2] ^ tv0; uint2 e2 = u45[2] ^ tv1;
            uint4 d3 = u03[3] ^ tv0; uint2 e3 = u45[3] ^ tv1;
            mn0 = min(mn0, popcount(d0.x | d0.y | d0.z | d0.w | e0.x | e0.y));
            mn1 = min(mn1, popcount(d1.x | d1.y | d1.z | d1.w | e1.x | e1.y));
            mn2 = min(mn2, popcount(d2.x | d2.y | d2.z | d2.w | e2.x | e2.y));
            mn3 = min(mn3, popcount(d3.x | d3.y | d3.z | d3.w | e3.x | e3.y));
        }
        uint mn = min(min(mn0, mn1), min(mn2, mn3));
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}

// ===========================================================================
// 6. Q = 64 (F_64, char 2, 6 bit-planes, tail_k=1 => 63 entries, 1.5 KB SRAM)
// ===========================================================================
kernel void bz_q64_32_kernel(
    device const uint4* g_p03 [[buffer(0)]],
    device const uint2* g_p45 [[buffer(1)]],
    device const W17MetalTask* tasks [[buffer(2)]],
    constant KernelParams& P [[buffer(3)]],
    device atomic_uint* out_fail_wt [[buffer(4)]],
    uint tg_id [[threadgroup_position_in_grid]],
    uint tid [[thread_position_in_threadgroup]],
    uint tg_size [[threads_per_threadgroup]]
) {
    if (tg_id >= P.n_tasks) return;
    W17MetalTask tk = tasks[tg_id];

    threadgroup uint4 t03[63];
    threadgroup uint2 t45[63];
    uint rLast = get_sub(tk, P.w_eff - 1u);

    for (uint i = tid; i < 63u; i += tg_size) {
        uint idx = rLast * 64u + (i + 1u);
        t03[i] = g_p03[idx];
        t45[i] = g_p45[idx];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    uint r0 = get_sub(tk, 0u);
    uint4 base03 = g_p03[r0 * 64u + 1u];
    uint2 base45 = g_p45[r0 * 64u + 1u];
    uint orow[8];
    const uint outer_k = P.outer_k;
    for (uint j = 0u; j < outer_k; ++j) orow[j] = get_sub(tk, 1u + j);

    const uint o_start = tk.outer_start;
    const uint o_count = tk.outer_count;
    const uint need = P.need_other;
    uint local_min = 255u;

    const uint stride = tg_size * 4u;
    for (uint off = tid * 4u; off < o_count; off += stride) {
        uint rem_cnt = min(4u, o_count - off);
        uint4 u03[4];
        uint2 u45[4];
        for (uint b = 0u; b < rem_cnt; ++b) {
            uint code = o_start + off + b;
            uint4 v03 = base03;
            uint2 v45 = base45;
            for (uint j = 0u; j < outer_k; ++j) {
                uint a = 1u + (code % 63u);
                code /= 63u;
                uint idx = orow[j] * 64u + a;
                v03 ^= g_p03[idx];
                v45 ^= g_p45[idx];
            }
            u03[b] = v03;
            u45[b] = v45;
        }
        for (uint b = rem_cnt; b < 4u; ++b) {
            u03[b] = u03[0];
            u45[b] = u45[0];
        }

        uint mn0 = 255u, mn1 = 255u, mn2 = 255u, mn3 = 255u;
        for (uint i = 0u; i < 63u; ++i) {
            uint4 tv0 = t03[i];
            uint2 tv1 = t45[i];
            uint4 d0 = u03[0] ^ tv0; uint2 e0 = u45[0] ^ tv1;
            uint4 d1 = u03[1] ^ tv0; uint2 e1 = u45[1] ^ tv1;
            uint4 d2 = u03[2] ^ tv0; uint2 e2 = u45[2] ^ tv1;
            uint4 d3 = u03[3] ^ tv0; uint2 e3 = u45[3] ^ tv1;
            mn0 = min(mn0, popcount(d0.x | d0.y | d0.z | d0.w | e0.x | e0.y));
            mn1 = min(mn1, popcount(d1.x | d1.y | d1.z | d1.w | e1.x | e1.y));
            mn2 = min(mn2, popcount(d2.x | d2.y | d2.z | d2.w | e2.x | e2.y));
            mn3 = min(mn3, popcount(d3.x | d3.y | d3.z | d3.w | e3.x | e3.y));
        }
        uint mn = min(min(mn0, mn1), min(mn2, mn3));
        if (mn < local_min) local_min = mn;
    }

    if (local_min < need) {
        atomic_fetch_min_explicit(out_fail_wt, P.w_eff + local_min, memory_order_relaxed);
    }
}
