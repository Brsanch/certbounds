// Pure-C ABI bridge for optional Apple Metal GPU BZ leaf evaluation.
// Kept strictly separate from scripts/w17_sym_bz_verifier.cpp so the C++17
// verifier compiles standalone with -DW17_FORCE_NO_NEON=1 -Wall -Wextra -Werror
// on any platform without Objective-C++ or Metal headers.

#ifndef W17_SYM_BZ_METAL_H
#define W17_SYM_BZ_METAL_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// Compact GPU leaf task: one canonical subset (up to 12 row indices packed into
// sub0/sub1/sub2) and an outer-coefficient slice [outer_start, outer_start + outer_count).
typedef struct W17MetalTask {
    uint32_t sub0;
    uint32_t sub1;
    uint32_t sub2;
    uint32_t outer_start;
    uint32_t outer_count;
} W17MetalTask;

typedef struct W17MetalBlockCtx W17MetalBlockCtx;

// Initialize global Metal device, command queue, and precompiled sibling
// "<exe_path>.metallib" verified against its compile-time SHA-256 digest.
// Returns 1 on success, 0 on failure.
int w17_metal_init(const char* exe_path);

// Create per-block GPU generator buffers for one systematic block of check_systematic_block.
// Supports Q in {4, 9, 16} with 1 <= r_cols <= 64, and Q in {25, 49, 64} with 1 <= r_cols <= 32.
// sr_flat has shape [k_rows * Q * r_cols] (row-major); add_tbl has [Q * Q]; neg_tbl has [Q].
// Returns NULL if unsupported or on allocation error.
W17MetalBlockCtx* w17_metal_create_block(
    int Q,
    int p,
    int k_rows,
    int r_cols,
    const uint8_t* sr_flat,
    const uint8_t* add_tbl,
    const uint8_t* neg_tbl
);

// Evaluate a batch of homogeneous (w_eff, need_other) tasks synchronously on GPU.
// Sets *out_fail_wt to the minimum total codeword weight < w_eff + need_other found,
// or 0xFFFFFFFFu if every codeword in the batch has parity weight >= need_other.
// Returns 0 on success (command buffer completed cleanly), non-zero on Metal error (fail-closed).
int w17_metal_eval_batch(
    W17MetalBlockCtx* ctx,
    uint32_t w_eff,
    uint32_t tail_k,
    uint32_t need_other,
    const W17MetalTask* tasks,
    uint32_t n_tasks,
    uint32_t* out_fail_wt
);

// Release per-block Metal buffers. Safe to call with NULL.
void w17_metal_destroy_block(W17MetalBlockCtx* ctx);

#ifdef __cplusplus
}
#endif

#endif  // W17_SYM_BZ_METAL_H
