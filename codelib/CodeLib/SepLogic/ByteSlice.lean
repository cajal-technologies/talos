import CodeLib.SepLogic.WasmHeap
import CodeLib.WordCodec.UInt32

/-!
# Byte slices and word slices

Exclusive ownership of one non-wrapping byte range, and the same range seen
as an array of little-endian `u32` words.  `ByteSlice` packs `pointsToBytes`
with the fact that the range does not wrap around the address space.
`WordSlice` adds four-byte alignment and packs the bytes as
`WordCodec.u32le.serialize values`.  `WordCells` is the byte view of a word
list without those two facts.

The lemmas do three things:

* split and join a byte slice at a list boundary (`ByteSlice_append`), and
  read a one-byte slice as one owned byte (`ByteSlice_singleton`);
* move between the byte view, the single-word view, and the word-array view
  (`ByteSlice_four_as_word`, `ByteSlice_serialize_as_WordSlice`,
  `arrayAt_eq_wordCells`);
* focus one word cell for a load or a store and get the slice back
  (`ByteSlice_storeAnyWordFocus`, `ByteSlice_storeWordFocus`,
  `WordSlice_get`).

`WordCodec.serialize_of_deserialize_eq_some` is the pure reader direction.
A byte list that `deserialize` accepts is the serialization of the values
that it returns.

This module states the byte-slice predicates of
`Project.Mergesort.Representations` with an explicit memory index.  At
memory `0`, each slice predicate and slice lemma here is the statement of
its namesake in that file.  `encodeU32_eq_u32Bytes`,
`encodeU32_decodeU32_of_length`, `decodeWords` and `byteOffset_toNat` have
the same statements in both files.  Mergesort names
`u32le_serialize_decodeWords_of_length` `serialize_decodeWords_of_length`.
`ByteSlice_singleton` has no namesake there.

The definitions live in the namespace `Wasm.SepLogic.Slices`, not in
`Wasm.SepLogic`.  The mergesort proofs open `Wasm.SepLogic` together with
`Project.Mergesort.Representations` and use the names above without a
prefix.  A second `WordSlice` in `Wasm.SepLogic` would make those names
ambiguous.  The sub-namespace keeps the original names and keeps the
mergesort files unchanged.

The module stays at the list level: `append`, `cons`, and `arrayAt`.  It does
not state byte-window focus lemmas over `take` and `drop`.
-/

namespace Wasm.WordCodec

variable {W : Type}

/-- Packed serialization splits at a list boundary. -/
theorem serialize_append (codec : WordCodec W) (xs ys : List W) :
    codec.serialize (xs ++ ys) = codec.serialize xs ++ codec.serialize ys := by
  simp [serialize]

attribute [simp] u32le_width

@[simp] theorem u32le_serialize_length (values : List UInt32) :
    (u32le.serialize values).length = 4 * values.length := by
  rw [serialize_length]; rfl

/-- Deserialization is injective on its accepted inputs when `encode` undoes
`decode` on every chunk of width `codec.width`.  This is the inverse of
`deserialize_serialize`. -/
theorem serialize_of_deserialize_eq_some (codec : WordCodec W)
    (hinv : ∀ chunk : List UInt8, chunk.length = codec.width →
      codec.encode (codec.decode chunk) = chunk) :
    ∀ (values : List W) (bytes : List UInt8),
      codec.deserialize bytes = some values → codec.serialize values = bytes := by
  intro values
  induction values with
  | nil =>
      intro bytes h
      cases bytes with
      | nil => rfl
      | cons first rest =>
          rw [deserialize] at h
          split at h
          · simp at h
          · obtain ⟨_, _, htail⟩ := Option.map_eq_some_iff.mp h
            exact absurd htail (List.cons_ne_nil _ _)
  | cons value values ih =>
      intro bytes h
      cases bytes with
      | nil => simp at h
      | cons first rest =>
          rw [deserialize] at h
          split at h
          · simp at h
          · rename_i hlong
            obtain ⟨tail, htail, hcons⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hvalue, htailEq⟩ := List.cons.inj hcons
            have hchunk : ((first :: rest).take codec.width).length = codec.width := by
              simp only [List.length_take]; omega
            subst htailEq
            rw [serialize_cons, ← hvalue, hinv _ hchunk, ih _ htail]
            exact List.take_append_drop _ _

end Wasm.WordCodec

namespace Wasm.SepLogic.Slices

open Iris Std

/-! ## The `u32le` codec and the byte primitive -/

/-- The bytes that `WordCodec.u32le` writes are the bytes that `pointsTo_u32`
owns. -/
theorem encodeU32_eq_u32Bytes (value : UInt32) :
    WordCodec.encodeU32 value =
      [u32Byte value 0, u32Byte value 1, u32Byte value 2, u32Byte value 3] := by
  rfl

/-- Every four-byte list is the encoding of the word that `decodeU32` reads
from it. -/
theorem encodeU32_decodeU32_of_length
    (bytes : List UInt8) (hlength : bytes.length = 4) :
    WordCodec.encodeU32 (WordCodec.decodeU32 bytes) = bytes := by
  rcases bytes with _ | ⟨b0, bytes⟩
  · simp at hlength
  rcases bytes with _ | ⟨b1, bytes⟩
  · simp at hlength
  rcases bytes with _ | ⟨b2, bytes⟩
  · simp at hlength
  rcases bytes with _ | ⟨b3, bytes⟩
  · simp at hlength
  rcases bytes with _ | ⟨extra, bytes⟩
  · simp only [WordCodec.encodeU32, WordCodec.decodeU32]
    rw [UInt32.packBytes_byte0, UInt32.packBytes_byte1,
      UInt32.packBytes_byte2, UInt32.packBytes_byte3]
  · simp at hlength

/-- The word view of a byte list made of complete four-byte chunks.  A
trailing partial chunk is dropped.  Callers use
`u32le_serialize_decodeWords_of_length`, which needs an exact length, so the
partial case never describes a live allocation. -/
def decodeWords : List UInt8 → List UInt32
  | b0 :: b1 :: b2 :: b3 :: rest =>
      WordCodec.decodeU32 [b0, b1, b2, b3] :: decodeWords rest
  | _ => []

/-- Every `4 * count`-byte list is the serialization of its `count`-word
view. -/
theorem u32le_serialize_decodeWords_of_length (bytes : List UInt8) (count : Nat)
    (hlength : bytes.length = 4 * count) :
    WordCodec.u32le.serialize (decodeWords bytes) = bytes ∧
      (decodeWords bytes).length = count := by
  induction count generalizing bytes with
  | zero =>
      have : bytes = [] := by simpa using hlength
      subst bytes
      simp [decodeWords]
  | succ count ih =>
      rcases bytes with _ | ⟨b0, bytes⟩
      · simp at hlength
      rcases bytes with _ | ⟨b1, bytes⟩
      · simp at hlength; omega
      rcases bytes with _ | ⟨b2, bytes⟩
      · simp at hlength; omega
      rcases bytes with _ | ⟨b3, rest⟩
      · simp at hlength; omega
      have hrest : rest.length = 4 * count := by
        simp only [List.length_cons, Nat.mul_succ] at hlength; omega
      have hind := ih rest hrest
      constructor
      · change WordCodec.u32le.serialize
          (WordCodec.decodeU32 [b0, b1, b2, b3] :: decodeWords rest) =
            b0 :: b1 :: b2 :: b3 :: rest
        rw [WordCodec.serialize_cons]
        change WordCodec.encodeU32 (WordCodec.decodeU32 [b0, b1, b2, b3]) ++
            WordCodec.u32le.serialize (decodeWords rest) = _
        rw [encodeU32_decodeU32_of_length [b0, b1, b2, b3] (by simp), hind.1]
        simp
      · change (WordCodec.decodeU32 [b0, b1, b2, b3] ::
          decodeWords rest).length = count + 1
        simp [hind.2]

/-! ## Offsets that do not wrap -/

/-- A byte offset inside a non-wrapping range has the expected address. -/
theorem byteOffset_toNat (ptr : UInt32) (count : Nat)
    (h : ptr.toNat + count < UInt32.size) :
    (ptr + UInt32.ofNat count).toNat = ptr.toNat + count :=
  UInt32.add_ofNat_toNat_noWrap ptr count
    (by simpa only [UInt32.size] using (show count < UInt32.size by omega))
    (by simpa only [UInt32.size] using h)

section Ownership

variable {α : Type} [WasmHeapGS α]

/-! ## Byte slices -/

/-- Exclusive ownership of one initialized byte range that does not wrap
around the address space.  In-bounds facts about the physical memory come
from `stateInterp`; this predicate does not repeat them. -/
def ByteSlice (memId : Nat) (ptr : UInt32) (bytes : List UInt8) :
    IProp (WasmHeapGF α) :=
  iprop(⌜ptr.toNat + bytes.length < UInt32.size⌝ ∗
    pointsToBytes memId ptr bytes)

/-- Split a byte slice at a list boundary, and join two adjacent slices. -/
theorem ByteSlice_append (memId : Nat) (ptr : UInt32)
    (left right : List UInt8) :
    ByteSlice (α := α) memId ptr (left ++ right) ⊣⊢
      iprop(ByteSlice memId ptr left ∗
        ByteSlice memId (ptr + UInt32.ofNat left.length) right) := by
  unfold ByteSlice
  simp only [List.length_append]
  constructor
  · iintro ⟨%hnowrap, Hbytes⟩
    icases (pointsToBytes_append memId ptr left right).mp $$ Hbytes with
      ⟨Hleft, Hright⟩
    have hleftNowrap :
        ptr.toNat + left.length < UInt32.size := by omega
    have hoffset := byteOffset_toNat ptr left.length hleftNowrap
    have hrightNowrap :
        (ptr + UInt32.ofNat left.length).toNat + right.length <
          UInt32.size := by omega
    isplitl [Hleft]
    · iframe Hleft
      ipureexact hleftNowrap
    · iframe Hright
      ipureexact hrightNowrap
  · iintro ⟨⟨%hleftNowrap, Hleft⟩,
        ⟨%hrightNowrap, Hright⟩⟩
    have hoffset := byteOffset_toNat ptr left.length hleftNowrap
    have hnowrap :
        ptr.toNat + (left.length + right.length) < UInt32.size := by
      rw [hoffset] at hrightNowrap; omega
    isplitl_pureexact hnowrap
    · iapply_frame (pointsToBytes_append memId ptr left right).mpr

/-- A one-byte slice is one owned byte. -/
theorem ByteSlice_singleton (memId : Nat) (ptr : UInt32) (byte : UInt8) :
    ByteSlice (α := α) memId ptr [byte] ⊣⊢
      iprop(⌜ptr.toNat + 1 < UInt32.size⌝ ∗ (⟨memId, ptr⟩ ↦w byte)) := by
  unfold ByteSlice
  exact BI.sep_congr .rfl
    ((pointsToBytes_cons memId ptr byte []).trans
      ((BI.sep_congr_right (pointsToBytes_nil memId (ptr + 1))).trans BI.sep_emp))

/-! ## Word slices -/

/-- The bytes of a little-endian word list, without the alignment and
no-wrap facts that `WordSlice` packs. -/
abbrev WordCells (memId : Nat) (ptr : UInt32) (values : List UInt32) :
    IProp (WasmHeapGF α) :=
  pointsToBytes memId ptr (WordCodec.u32le.serialize values)

/-- Four-aligned, initialized, non-wrapping ownership of a word array. -/
def WordSlice (memId : Nat) (ptr : UInt32) (values : List UInt32) :
    IProp (WasmHeapGF α) :=
  iprop(⌜ptr.toNat % 4 = 0⌝ ∗
    ByteSlice memId ptr (WordCodec.u32le.serialize values))

/-- At an aligned address, the byte view and the word-array view of a
serialized word list are the same ownership. -/
theorem ByteSlice_serialize_as_WordSlice (memId : Nat) (ptr : UInt32)
    (values : List UInt32) (halign : ptr.toNat % 4 = 0) :
    ByteSlice (α := α) memId ptr (WordCodec.u32le.serialize values) ⊣⊢
      WordSlice memId ptr values := by
  unfold WordSlice
  constructor
  · iintro Hbytes
    isplitl_pureexact halign
    · iexact Hbytes
  · iintro ⟨%_halign, Hbytes⟩
    iexact Hbytes

/-- At a non-wrapping four-byte slot, the byte view and the single-word view
are the same ownership. -/
theorem ByteSlice_four_as_word (memId : Nat) (ptr : UInt32)
    (bytes : List UInt8)
    (hlength : bytes.length = 4)
    (hnowrap : ptr.toNat + 4 < UInt32.size) :
    ByteSlice (α := α) memId ptr bytes ⊣⊢
      pointsTo_u32 memId ptr (WordCodec.decodeU32 bytes) := by
  let word := WordCodec.decodeU32 bytes
  have hencoded :
      [u32Byte word 0, u32Byte word 1, u32Byte word 2, u32Byte word 3] =
        bytes := by
    rw [← encodeU32_eq_u32Bytes]; exact encodeU32_decodeU32_of_length bytes hlength
  constructor
  · iintro Hslice
    isimp only [ByteSlice] at Hslice
    icases Hslice with ⟨%_hsliceNowrap, Hbytes⟩
    iapply (pointsTo_u32_as_bytes memId ptr word).mpr
    irw_exact [hencoded] with Hbytes
  · iintro Hword
    unfold ByteSlice
    isplitl_pureexact (by simpa [hlength] using hnowrap)
    · ihave Hbytes := (pointsTo_u32_as_bytes memId ptr word).mp $$ Hword
      ihave Hbytes' : pointsToBytes memId ptr bytes $$ [Hbytes]
      · irw_exact [← hencoded] with Hbytes
      iexact Hbytes'

/-- Focus a four-byte slice for a word store of any value.  The continuation
returns the slice as the serialization of the new word. -/
theorem ByteSlice_storeAnyWordFocus (memId : Nat) (ptr : UInt32)
    (oldBytes : List UInt8)
    (hlength : oldBytes.length = 4)
    (hnowrap : ptr.toNat + 4 < UInt32.size) :
    ByteSlice (α := α) memId ptr oldBytes ⊢
      iprop(pointsTo_u32 memId ptr (WordCodec.decodeU32 oldBytes) ∗
        (∀ newValue : UInt32, pointsTo_u32 memId ptr newValue -∗
          ByteSlice memId ptr (WordCodec.u32le.serialize [newValue]))) := by
  iintro Hslice
  ihave Hold := (ByteSlice_four_as_word memId ptr oldBytes hlength hnowrap).mp $$
    Hslice
  isplitl_exact Hold
  · iintro %newValue
    iintro Hnew
    have hnewLength : (WordCodec.u32le.serialize [newValue]).length = 4 := by
      simp
    have hdecode :
        WordCodec.decodeU32 (WordCodec.u32le.serialize [newValue]) = newValue := by
      change WordCodec.decodeU32 (WordCodec.encodeU32 newValue) = newValue
      exact WordCodec.u32le.decode_encode newValue
    iapply (ByteSlice_four_as_word memId ptr (WordCodec.u32le.serialize [newValue])
      hnewLength hnowrap).mpr
    irw_exact [hdecode] with Hnew

/-- Focus a four-byte slice for one word store of a known value. -/
theorem ByteSlice_storeWordFocus (memId : Nat) (ptr : UInt32)
    (oldBytes : List UInt8) (newValue : UInt32)
    (hlength : oldBytes.length = 4)
    (hnowrap : ptr.toNat + 4 < UInt32.size) :
    ByteSlice (α := α) memId ptr oldBytes ⊢
      iprop(pointsTo_u32 memId ptr (WordCodec.decodeU32 oldBytes) ∗
        (pointsTo_u32 memId ptr newValue -∗
          ByteSlice memId ptr (WordCodec.u32le.serialize [newValue]))) := by
  iintro Hslice
  ihave ⟨Hold, Hclose⟩ := ByteSlice_storeAnyWordFocus memId ptr oldBytes
    hlength hnowrap $$ Hslice
  isplitl_exact Hold
  ispecialize Hclose $$ %newValue
  iexact Hclose

/-- `arrayAt` and the `u32le` serialization describe the same bytes. -/
theorem arrayAt_eq_wordCells (memId : Nat) (ptr : UInt32) (values : List UInt32) :
    arrayAt (α := α) memId ptr values ⊣⊢ WordCells memId ptr values := by
  induction values generalizing ptr with
  | nil => exact .rfl
  | cons value rest ih =>
      simp only [arrayAt, WordCells, WordCodec.serialize_cons]
      change pointsTo_u32 memId ptr value ∗ arrayAt memId (ptr + 4) rest ⊣⊢
        pointsToBytes memId ptr
          (WordCodec.encodeU32 value ++ WordCodec.u32le.serialize rest)
      rw [encodeU32_eq_u32Bytes]; exact (BI.sep_congr
          (pointsTo_u32_as_bytes memId ptr value)
          (by simpa using ih (ptr + 4))).trans
        (pointsToBytes_append memId ptr
          [u32Byte value 0, u32Byte value 1,
            u32Byte value 2, u32Byte value 3]
          (WordCodec.u32le.serialize rest)).symm

/-- Focus one word cell for a load.  The continuation returns the same word
slice.  The index premise is the bounds check of the generated code. -/
theorem WordSlice_get (memId : Nat) (ptr : UInt32) (values : List UInt32)
    (k : Nat) (hk : k < values.length) :
    WordSlice (α := α) memId ptr values ⊢
      iprop(pointsTo_u32 memId (ptr + 4 * UInt32.ofNat k) values[k] ∗
        (pointsTo_u32 memId (ptr + 4 * UInt32.ofNat k) values[k] -∗
          WordSlice memId ptr values)) := by
  unfold WordSlice ByteSlice
  iintro ⟨%halign, %hnowrap, Hbytes⟩
  ihave Harray : arrayAt memId ptr values $$ [Hbytes]
  · iapply_exact (arrayAt_eq_wordCells memId ptr values).mpr with Hbytes
  ihave ⟨Hcell, Hclose⟩ := arrayAt_get memId ptr values k hk $$ Harray
  isplitl_exact Hcell
  · iintro Hcell
    ihave Harray := Hclose $$ Hcell
    ihave Hbytes : WordCells memId ptr values $$ [Harray]
    · iapply_exact (arrayAt_eq_wordCells memId ptr values).mp with Harray
    iframe_pureexact using [Hbytes] => ⟨halign, hnowrap⟩

end Ownership

end Wasm.SepLogic.Slices
