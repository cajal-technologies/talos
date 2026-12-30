import CodeLib.RustStd.HashMap.SortingNetwork

/-!
# The two sorting networks of the compiled small sort

The compiled `sort_unstable_by_key` of the entry buffer sorts a short run
with a fixed comparator network.  Absolute function 24 of
`programs/rust/build/rust_hash_map/program.wat` holds two such networks as
straight-line code.  The first block, WAT lines 6233 to 7008, sorts nine
entries with 25 comparators.  The second block, WAT lines 7016 to 8389,
sorts thirteen entries with 45 comparators.  Neither block holds a branch
instruction.

One comparator is one `i32.lt_u` on two key loads and then three `select`
instructions: one picks the whole eight-byte entry that goes to the low
slot, one picks the value word of the high slot, and one picks the key
word of the high slot.  The first block has 75 `select` instructions and
the second has 135, which is three per comparator.  A comparator writes
its two slots back with one `i64.store` at the low slot and two
`i32.store` at the high slot, so the store offsets name the two slots.
The lists `sort9Net` and `sort13Net` below are read from those offsets,
divided by the eight-byte entry stride.

The exhaustive checks use `decide +kernel`, so the Lean kernel itself
runs every one of the 512 masks of the first network and the 8192 masks
of the second.  No check is given to the compiler.

The declarations keep the namespace `Wasm.RustStd.HashMap.Table` of
`CodeLib.RustStd.HashMap.SortingNetwork`.
-/

namespace Wasm.RustStd.HashMap.Table

/-! ## The two networks of the compiled sort -/

/-- The 25 comparators of the nine-entry block of absolute function 24,
WAT lines 6233 to 7008.  Each pair is the two store offsets of one
comparator, divided by the eight-byte entry stride. -/
def sort9Net : List Comparator :=
  [(0, 3), (1, 7), (2, 5), (4, 8), (0, 7), (2, 4), (3, 8), (5, 6),
   (0, 2), (1, 3), (4, 5), (7, 8), (1, 4), (3, 6), (5, 7), (0, 1),
   (2, 4), (3, 5), (6, 8), (2, 3), (4, 5), (6, 7), (1, 2), (3, 4),
   (5, 6)]

/-- The 45 comparators of the thirteen-entry block of absolute function
24, WAT lines 7016 to 8389. -/
def sort13Net : List Comparator :=
  [(0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8), (1, 6), (2, 3),
   (4, 11), (7, 9), (8, 10), (0, 4), (1, 2), (3, 6), (7, 8), (9, 10),
   (11, 12), (4, 6), (5, 9), (8, 11), (10, 12), (0, 5), (3, 8), (4, 7),
   (6, 11), (9, 10), (0, 1), (2, 5), (6, 9), (7, 8), (10, 11), (1, 3),
   (2, 4), (5, 6), (9, 10), (1, 2), (3, 4), (5, 7), (6, 8), (2, 3),
   (4, 5), (6, 7), (8, 9), (3, 4), (5, 6)]

theorem sort9Net_range :
    ∀ c ∈ sort9Net, c.1 < 9 ∧ c.2 < 9 ∧ c.1 ≠ c.2 := by decide

theorem sort13Net_range :
    ∀ c ∈ sort13Net, c.1 < 13 ∧ c.2 < 13 ∧ c.1 ≠ c.2 := by decide

/-- The kernel runs the nine-entry network on all 512 masks. -/
theorem sort9Net_masks :
    ∀ m < 2 ^ 9, sortedMask 9 (applyMask sort9Net m) = true := by
  decide +kernel

/-- The nine-entry block of the compiled sort sorts nine keys. -/
theorem sort9Net_sorts : sortsAll sort9Net 9 :=
  zeroOne sort9Net 9 sort9Net_range sort9Net_masks

/-! The thirteen-entry check runs 8192 masks.  It is cut into eight
blocks of 1024 masks so that one kernel run stays small. -/

private theorem sort13_chunk0 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 0 * 1024)) = true := by
  decide +kernel

private theorem sort13_chunk1 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 1 * 1024)) = true := by
  decide +kernel

private theorem sort13_chunk2 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 2 * 1024)) = true := by
  decide +kernel

private theorem sort13_chunk3 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 3 * 1024)) = true := by
  decide +kernel

private theorem sort13_chunk4 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 4 * 1024)) = true := by
  decide +kernel

private theorem sort13_chunk5 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 5 * 1024)) = true := by
  decide +kernel

private theorem sort13_chunk6 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 6 * 1024)) = true := by
  decide +kernel

private theorem sort13_chunk7 : ∀ m < 1024,
    sortedMask 13 (applyMask sort13Net (m + 7 * 1024)) = true := by
  decide +kernel

/-- The kernel runs the thirteen-entry network on all 8192 masks. -/
theorem sort13Net_masks :
    ∀ m < 2 ^ 13, sortedMask 13 (applyMask sort13Net m) = true := by
  intro m hm
  have hbound : m < 8192 := hm
  rcases Nat.lt_or_ge m 1024 with hc0 | hc0
  · have hchunk := sort13_chunk0 m hc0
    rwa [show m + 0 * 1024 = m by omega] at hchunk
  rcases Nat.lt_or_ge m 2048 with hc1 | hc1
  · have hchunk := sort13_chunk1 (m - 1024) (by omega)
    rwa [show m - 1024 + 1 * 1024 = m by omega] at hchunk
  rcases Nat.lt_or_ge m 3072 with hc2 | hc2
  · have hchunk := sort13_chunk2 (m - 2048) (by omega)
    rwa [show m - 2048 + 2 * 1024 = m by omega] at hchunk
  rcases Nat.lt_or_ge m 4096 with hc3 | hc3
  · have hchunk := sort13_chunk3 (m - 3072) (by omega)
    rwa [show m - 3072 + 3 * 1024 = m by omega] at hchunk
  rcases Nat.lt_or_ge m 5120 with hc4 | hc4
  · have hchunk := sort13_chunk4 (m - 4096) (by omega)
    rwa [show m - 4096 + 4 * 1024 = m by omega] at hchunk
  rcases Nat.lt_or_ge m 6144 with hc5 | hc5
  · have hchunk := sort13_chunk5 (m - 5120) (by omega)
    rwa [show m - 5120 + 5 * 1024 = m by omega] at hchunk
  rcases Nat.lt_or_ge m 7168 with hc6 | hc6
  · have hchunk := sort13_chunk6 (m - 6144) (by omega)
    rwa [show m - 6144 + 6 * 1024 = m by omega] at hchunk
  rcases Nat.lt_or_ge m 8192 with hc7 | hc7
  · have hchunk := sort13_chunk7 (m - 7168) (by omega)
    rwa [show m - 7168 + 7 * 1024 = m by omega] at hchunk
  omega

/-- The thirteen-entry block of the compiled sort sorts thirteen keys. -/
theorem sort13Net_sorts : sortsAll sort13Net 13 :=
  zeroOne sort13Net 13 sort13Net_range sort13Net_masks

end Wasm.RustStd.HashMap.Table
