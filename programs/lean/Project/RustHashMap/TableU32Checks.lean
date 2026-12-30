import CodeLib.RustStd.HashMap.TableU32

/-!
# Kernel checks of the table model on runs of `rust_hash_map`

The theorems in this file are kernel checks of the model in
`CodeLib.RustStd.HashMap.TableU32` on the inputs of interpreter runs of the
`rust_hash_map` module.  The seeds are the values that the program computed
in those runs.  The control bytes are the bytes that the model computes, and
the same bytes were found in the linear memory of the module after each run.
That comparison with memory was made outside this file.  Here the kernel
evaluates SipHash-1-3 and the table operations and confirms the recorded
bytes.  No proof in this file uses `native_decide`.

The declarations keep the namespace `Wasm.RustStd.HashMap.Table` of the model.
-/

namespace Wasm.RustStd.HashMap

namespace Table

/-! ### Kernel checks on the inputs of interpreter runs

Each run of an export computes its seeds from two addresses.  In the runs
below `k0` is `1048143` for `map_insert` and `1048191` for `map_remove`;
`k1` depends on the size of the input.  The model gets the seeds of the run
and reproduces the control bytes that the run left in memory. -/

/-- The first seed of the `map_insert` runs. -/
def insertK0 : UInt64 := 1048143

/-- The first seed of the `map_remove` runs. -/
def removeK0 : UInt64 := 1048191

/-- Three entries, as `map_insert` builds them from the wire. -/
def threeU32 : Table UInt32 UInt32 :=
  ofEntries (SipHash.hashU32 insertK0 1049712) [(1, 10), (2, 20), (3, 30)]

theorem threeU32_ctrl :
    threeU32.buckets = 4 ∧ threeU32.items = 3 ∧ threeU32.growthLeft = 0 ∧
    threeU32.ctrl = [255, 112, 69, 52, 255, 255, 255, 255, 255, 112, 69, 52] := by
  decide +kernel

/-- A fourth key resizes to eight buckets. -/
theorem threeU32_insert :
    let r := Table.insert (SipHash.hashU32 insertK0 1049712) threeU32 4 40
    r.1 = none ∧ r.2.buckets = 8 ∧ r.2.items = 4 ∧ r.2.growthLeft = 3 ∧
    r.2.ctrl = [29, 255, 69, 255, 255, 112, 52, 255, 29, 255, 69, 255, 255, 112, 52, 255] := by
  decide +kernel

/-- A present key with no growth left still resizes and keeps `items`. -/
theorem threeU32_insert_present :
    let r := Table.insert (SipHash.hashU32 insertK0 1049712) threeU32 2 21
    r.1 = some 20 ∧ r.2.buckets = 8 ∧ r.2.items = 3 ∧ r.2.growthLeft = 4 ∧
    r.2.ctrl = [255, 255, 69, 255, 255, 112, 52, 255, 255, 255, 69, 255, 255, 112, 52, 255] := by
  decide +kernel

/-- Fourteen entries fill a sixteen-bucket table. -/
def fourteenU32 : Table UInt32 UInt32 :=
  ofEntries (SipHash.hashU32 insertK0 1049928)
    [(1, 0), (8, 1), (15, 2), (22, 3), (29, 4), (36, 5), (43, 6), (50, 7), (57, 8),
      (64, 9), (71, 10), (78, 11), (85, 12), (92, 13)]

theorem fourteenU32_ctrl :
    fourteenU32.buckets = 16 ∧ fourteenU32.items = 14 ∧ fourteenU32.growthLeft = 0 ∧
    fourteenU32.ctrl = [21, 255, 17, 106, 32, 29, 79, 70, 255, 84, 16, 1, 79, 81, 13, 3,
      21, 255, 17, 106, 32, 29, 79, 70] := by
  decide +kernel

/-- The fifteenth key resizes to thirty-two buckets. -/
theorem fourteenU32_insert :
    let r := Table.insert (SipHash.hashU32 insertK0 1049928) fourteenU32 100 1000
    r.1 = none ∧ r.2.buckets = 32 ∧ r.2.items = 15 ∧ r.2.growthLeft = 13 ∧
    r.2.ctrl = [255, 255, 255, 255, 32, 255, 255, 255, 255, 21, 13, 255, 255, 255, 255, 255,
      255, 82, 17, 106, 255, 29, 79, 70, 255, 84, 16, 1, 79, 81, 3, 255,
      255, 255, 255, 255, 32, 255, 255, 255] := by
  decide +kernel

/-- Eight keys that fill the first window of a sixteen-bucket table. -/
def windowU32 : Table UInt32 UInt32 :=
  ofEntries (SipHash.hashU32 insertK0 1049880)
    [(1, 1), (1005, 1005), (2000, 2000), (3031, 3031), (4001, 4001), (5043, 5043),
      (6001, 6001), (7016, 7016)]

/-- A ninth key that starts in the full window lands in the second window. -/
theorem windowU32_insert :
    let r := Table.insert (SipHash.hashU32 insertK0 1049880) windowU32 5011 7
    windowU32.ctrl = [107, 29, 13, 2, 118, 18, 42, 101, 255, 255, 255, 255, 255, 255, 255, 255,
      107, 29, 13, 2, 118, 18, 42, 101] ∧
    r.1 = none ∧ r.2.items = 9 ∧ r.2.growthLeft = 5 ∧
    r.2.ctrl = [107, 29, 13, 2, 118, 18, 42, 101, 51, 255, 255, 255, 255, 255, 255, 255,
      107, 29, 13, 2, 118, 18, 42, 101] := by
  decide +kernel

/-- Eight keys in one window of a sixteen-bucket table, for `map_remove`. -/
def runU32 : Table UInt32 UInt32 :=
  ofEntries (SipHash.hashU32 removeK0 1049880)
    [(7, 7), (1003, 1003), (2015, 2015), (3026, 3026), (4017, 4017), (5005, 5005),
      (6014, 6014), (7005, 7005)]

/-- Erase inside a run of eight full bytes leaves a tombstone. -/
theorem runU32_remove :
    let r := Table.remove (SipHash.hashU32 removeK0 1049880) runU32 3026
    runU32.ctrl = [121, 52, 120, 38, 123, 21, 64, 4, 255, 255, 255, 255, 255, 255, 255, 255,
      121, 52, 120, 38, 123, 21, 64, 4] ∧
    r.1 = some 3026 ∧ r.2.items = 7 ∧ r.2.growthLeft = 6 ∧ r.2.ctrlAt 3 = DELETED ∧
    r.2.ctrl = [121, 52, 120, 128, 123, 21, 64, 4, 255, 255, 255, 255, 255, 255, 255, 255,
      121, 52, 120, 128, 123, 21, 64, 4] := by
  decide +kernel

/-- Seven keys in an eight-bucket table, for `map_remove`. -/
def sevenU32 : Table UInt32 UInt32 :=
  ofEntries (SipHash.hashU32 removeK0 1049744)
    [(3, 3), (1011, 1011), (2016, 2016), (3004, 3004), (4008, 4008), (5040, 5040),
      (6013, 6013)]

/-- The run is seven, so erase leaves `EMPTY` and returns the growth. -/
theorem sevenU32_remove :
    let r := Table.remove (SipHash.hashU32 removeK0 1049744) sevenU32 3004
    sevenU32.ctrl = [50, 78, 47, 27, 42, 101, 54, 255, 50, 78, 47, 27, 42, 101, 54, 255] ∧
    r.1 = some 3004 ∧ r.2.items = 6 ∧ r.2.growthLeft = 1 ∧ r.2.ctrlAt 3 = EMPTY ∧
    r.2.ctrl = [50, 78, 47, 255, 42, 101, 54, 255, 50, 78, 47, 255, 42, 101, 54, 255] := by
  decide +kernel

end Table

end Wasm.RustStd.HashMap
