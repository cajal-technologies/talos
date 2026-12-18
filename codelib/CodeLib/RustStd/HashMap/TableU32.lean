import CodeLib.RustStd.HashMap.TableRefinement
import CodeLib.RustStd.HashMap.SipHash

/-!
# The table model at the types of `rust_hash_map`

The crate `rust_hash_map` uses `HashMap<u32, u32>` with the default
`RandomState`, so it hashes each key with SipHash-1-3 over the four
little-endian bytes of the key.  This file fixes `K = V = UInt32` and the
hash `SipHash.hashU32 k0 k1` in the results of
`CodeLib.RustStd.HashMap.TableRefinement`.  The two seeds stay parameters:
the program derives them from two addresses at run time, and a proof about
one run reads them back from the memory of that run.

The statements have the shapes of the outputs in `Project.RustHashMap.Spec`:
`(HashMap.insert (HashMap.ofEntries es) k v).1` and `.2`,
`(HashMap.remove (HashMap.ofEntries es) k).1` and `.2`, `HashMap.get m k` for
a map `m` without repeated keys, `HashMap.containsKey`, `HashMap.len`, and
`sortByKey` of the table.  The one bound is `es.length <= 2 ^ 30`, which
keeps the bucket count below `2 ^ 32`.  The contracts in `Spec` assume
`entries.length < 2 ^ 32`.  This gap does not block the composition: one
wire entry is 8 bytes, and the memory of wasm32 holds at most 4 GiB, so the
program cannot read an input with more than `2 ^ 29` entries, and the
out-of-memory branch of `WritesOrOOM` covers those inputs.
-/

namespace Wasm.RustStd.HashMap

/-- The displaced value of `insert` is the old value of the key. -/
theorem insert_fst {K V : Type} [BEq K] (m : Map K V) (key : K) (value : V) :
    (HashMap.insert m key value).1 = HashMap.get m key := by
  unfold HashMap.insert HashMap.get
  cases m.find? (fun entry => entry.1 == key) <;> rfl

namespace Table

/-! ### The exports at `UInt32` -/

theorem wf_ofEntries_u32 (k0 k1 : UInt64) (es : Map UInt32 UInt32)
    (hn : es.length ≤ 2 ^ 30) :
    WF (SipHash.hashU32 k0 k1) (ofEntries (SipHash.hashU32 k0 k1) es) ∧
      Clean (ofEntries (SipHash.hashU32 k0 k1) es) ∧
      (ofEntries (SipHash.hashU32 k0 k1) es).buckets < 2 ^ 32 ∧
      (toList (ofEntries (SipHash.hashU32 k0 k1) es)).Perm (HashMap.ofEntries es) :=
  wf_ofEntries _ es hn

theorem sortByKey_ofEntries_u32 (k0 k1 : UInt64) (es : Map UInt32 UInt32)
    (hn : es.length ≤ 2 ^ 30) :
    sortByKey (toList (ofEntries (SipHash.hashU32 k0 k1) es)) =
      sortByKey (HashMap.ofEntries es) :=
  sortByKey_ofEntries (fun _ _ _ => UInt32.le_trans) UInt32.le_total
    (fun _ _ => UInt32.le_antisymm) _ es hn

theorem get_ofEntries_u32 (k0 k1 : UInt64) (es : Map UInt32 UInt32)
    (hn : es.length ≤ 2 ^ 30) (key : UInt32) :
    Table.get (SipHash.hashU32 k0 k1) (ofEntries (SipHash.hashU32 k0 k1) es) key =
      HashMap.get (HashMap.ofEntries es) key :=
  get_ofEntries _ es hn key

/-- The shape of `get_on_hashMap`: the input is a map without repeated keys. -/
theorem get_ofNodup_u32 (k0 k1 : UInt64) (m : Map UInt32 UInt32) (hnd : NodupKeys m)
    (hn : m.length ≤ 2 ^ 30) (key : UInt32) :
    Table.get (SipHash.hashU32 k0 k1) (ofEntries (SipHash.hashU32 k0 k1) m) key =
      HashMap.get m key := by
  rw [get_ofEntries _ m hn, ofEntries_eq_self_of_nodup hnd]

theorem containsKey_ofEntries_u32 (k0 k1 : UInt64) (es : Map UInt32 UInt32)
    (hn : es.length ≤ 2 ^ 30) (key : UInt32) :
    Table.containsKey (SipHash.hashU32 k0 k1) (ofEntries (SipHash.hashU32 k0 k1) es) key =
      HashMap.containsKey (HashMap.ofEntries es) key :=
  containsKey_ofEntries _ es hn key

theorem len_ofEntries_u32 (k0 k1 : UInt64) (es : Map UInt32 UInt32)
    (hn : es.length ≤ 2 ^ 30) :
    len (ofEntries (SipHash.hashU32 k0 k1) es) = HashMap.len (HashMap.ofEntries es) :=
  len_ofEntries _ es hn

/-- The shape of `insert_on_serialized`: the displaced value and the updated
map, the second up to the sort of the output. -/
theorem insert_ofEntries_u32 (k0 k1 : UInt64) (es : Map UInt32 UInt32)
    (hn : es.length ≤ 2 ^ 30) (key value : UInt32) :
    (Table.insert (SipHash.hashU32 k0 k1) (ofEntries (SipHash.hashU32 k0 k1) es) key value).1 =
        (HashMap.insert (HashMap.ofEntries es) key value).1 ∧
      sortByKey (toList (Table.insert (SipHash.hashU32 k0 k1)
          (ofEntries (SipHash.hashU32 k0 k1) es) key value).2) =
        sortByKey (HashMap.insert (HashMap.ofEntries es) key value).2 := by
  have h := insert_ofEntries (fun _ _ _ => UInt32.le_trans) UInt32.le_total
    (fun _ _ => UInt32.le_antisymm) (SipHash.hashU32 k0 k1) es hn key value
  exact ⟨by rw [h.1, insert_fst], h.2⟩

/-- The shape of `remove_on_serialized`. -/
theorem remove_ofEntries_u32 (k0 k1 : UInt64) (es : Map UInt32 UInt32)
    (hn : es.length ≤ 2 ^ 30) (key : UInt32) :
    (Table.remove (SipHash.hashU32 k0 k1) (ofEntries (SipHash.hashU32 k0 k1) es) key).1 =
        (HashMap.remove (HashMap.ofEntries es) key).1 ∧
      sortByKey (toList (Table.remove (SipHash.hashU32 k0 k1)
          (ofEntries (SipHash.hashU32 k0 k1) es) key).2) =
        sortByKey (HashMap.remove (HashMap.ofEntries es) key).2 :=
  remove_ofEntries (fun _ _ _ => UInt32.le_trans) UInt32.le_total
    (fun _ _ => UInt32.le_antisymm) _ es hn key

end Table

end Wasm.RustStd.HashMap
