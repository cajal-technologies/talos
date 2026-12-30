import CodeLib.SepLogic.WasmHeap
import CodeLib.SepLogic.SmallStepState

/-!
# Byte-range `pointsToBytes` slicing

Borrow/update a single byte of an owned byte range with a restoring wand
(`pointsToBytes_focus`, `pointsToBytes_focus_update`), split a range
(`pointsToBytes_take_drop`), and obtain four consecutive `(ptr + n).toNat`
address facts (`wordAccessFacts`).
-/

namespace Wasm.SepLogic

open Wasm
open Iris Iris.BI Iris.ProgramLogic Language.Notation Iris.Std
open Wasm.SepLogic Wasm.SmallStep

/-- Four-byte address facts obtained without bit-vector automation. -/
theorem wordAccessFacts (ptr : UInt32) (offset : Nat)
    (hfit : ptr.toNat + offset + 4 < UInt32.size) :
    (ptr + UInt32.ofNat offset).toNat = ptr.toNat + offset ∧
    ((ptr + UInt32.ofNat offset) + 1).toNat =
      (ptr + UInt32.ofNat offset).toNat + 1 ∧
    ((ptr + UInt32.ofNat offset) + 2).toNat =
      (ptr + UInt32.ofNat offset).toNat + 2 ∧
    ((ptr + UInt32.ofNat offset) + 3).toNat =
      (ptr + UInt32.ofNat offset).toNat + 3 := by
  have hsize : UInt32.size = 4294967296 := rfl
  have hoff : (ptr + UInt32.ofNat offset).toNat = ptr.toNat + offset :=
    Wasm.SepLogic.UInt32.add_ofNat_toNat_noWrap ptr offset (by omega) (by omega)
  exact ⟨hoff, UInt32.addSteps4 (ptr + UInt32.ofNat offset) (by omega)⟩

/-- Borrow one byte from an owned byte range and return a wand that restores
the original range. -/
theorem pointsToBytes_focus {hlc : HasLC} {α : Type}
    [WasmSmallStepGS hlc α]
    (memId : Nat) (addr : UInt32) (bytes : List UInt8) (i : Nat)
    (hi : i < bytes.length) :
    pointsToBytes (α := α) memId addr bytes ⊢
      (iprop% ∃ byte : UInt8,
        (⟨memId, addr + UInt32.ofNat i⟩ ↦w byte) ∗
        (((⟨memId, addr + UInt32.ofNat i⟩ ↦w byte) -∗
          pointsToBytes memId addr bytes) ∗
        ⌜bytes[i]? = some byte⌝)) := by
  induction bytes generalizing addr i with
  | nil => simp at hi
  | cons head tail ih =>
      iintro Hbytes
      ihave Hsplit := (pointsToBytes_cons memId addr head tail).mp $$ Hbytes
      icases Hsplit with ⟨Hhead, Htail⟩
      cases i with
      | zero =>
          have hzero : UInt32.ofNat 0 = 0 := by decide
          iexists head
          isplitl [Hhead]
          · rw [hzero, UInt32.add_zero]
            iexact Hhead
          · isplitl [Htail]
            · rw [hzero, UInt32.add_zero]
              iintro Hhead
              iapply (pointsToBytes_cons memId addr head tail).mpr
              iframe
            · ipureintro
              rfl
      | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          ihave Hfocus := ih (addr + 1) j hi $$ Htail
          icases Hfocus with ⟨%byte, Hbyte, Hput, %hbyte⟩
          iexists byte
          rw [← byte_offset_succ addr j]
          isplitl [Hbyte]
          · iexact Hbyte
          · isplitl [Hhead Hput]
            · iintro Hbyte
              iapply (pointsToBytes_cons memId addr head tail).mpr
              isplitl [Hhead]
              · iexact Hhead
              · iapply Hput
                rw [byte_offset_succ addr j]
                iexact Hbyte
            · ipureintro
              simpa only [List.getElem?_cons_succ] using hbyte

/-- Borrow one byte and rebuild the range with an updated byte. -/
theorem pointsToBytes_focus_update {hlc : HasLC} {α : Type}
    [WasmSmallStepGS hlc α]
    (memId : Nat) (addr : UInt32) (bytes : List UInt8) (i : Nat)
    (hi : i < bytes.length) :
    pointsToBytes (α := α) memId addr bytes ⊢
      (iprop% ∃ byte : UInt8,
        (⟨memId, addr + UInt32.ofNat i⟩ ↦w byte) ∗
        ((∀ newByte : UInt8,
          (⟨memId, addr + UInt32.ofNat i⟩ ↦w newByte) -∗
          pointsToBytes memId addr (bytes.set i newByte)) ∗
        ⌜bytes[i]? = some byte⌝)) := by
  induction bytes generalizing addr i with
  | nil => simp at hi
  | cons head tail ih =>
      iintro Hbytes
      ihave Hsplit := (pointsToBytes_cons memId addr head tail).mp $$ Hbytes
      icases Hsplit with ⟨Hhead, Htail⟩
      cases i with
      | zero =>
          have hzero : UInt32.ofNat 0 = 0 := by decide
          iexists head
          isplitl [Hhead]
          · rw [hzero, UInt32.add_zero]
            iexact Hhead
          · isplitl [Htail]
            · iintro %newByte Hnew
              simp only [List.set]
              iapply (pointsToBytes_cons memId addr newByte tail).mpr
              isplitl [Hnew]
              · rw [hzero, UInt32.add_zero]
                iexact Hnew
              · iexact Htail
            · ipureintro
              rfl
      | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          ihave Hfocus := ih (addr + 1) j hi $$ Htail
          icases Hfocus with ⟨%byte, Hbyte, Hput, %hbyte⟩
          iexists byte
          rw [← byte_offset_succ addr j]
          isplitl [Hbyte]
          · iexact Hbyte
          · isplitl [Hhead Hput]
            · iintro %newByte Hnew
              simp only [List.set]
              iapply (pointsToBytes_cons memId addr head
                (tail.set j newByte)).mpr
              isplitl [Hhead]
              · iexact Hhead
              · ispecialize Hput $$ %newByte
                iapply Hput
                rw [byte_offset_succ addr j]
                iexact Hnew
            · ipureintro
              simpa only [List.getElem?_cons_succ] using hbyte

/-- Split an owned byte range after `n` bytes. -/
theorem pointsToBytes_take_drop {hlc : HasLC} {α : Type}
    [WasmSmallStepGS hlc α]
    (memId : Nat) (addr : UInt32) (bytes : List UInt8) (n : Nat)
    (hn : n ≤ bytes.length) :
    pointsToBytes (α := α) memId addr bytes ⊢
      (iprop% pointsToBytes memId addr (bytes.take n) ∗
        pointsToBytes memId (addr + UInt32.ofNat n) (bytes.drop n)) := by
  have hlen : (bytes.take n).length = n := List.length_take_of_le hn
  iintro Hbytes
  ihave Hbytes' : pointsToBytes memId addr
      (bytes.take n ++ bytes.drop n) $$ [Hbytes]
  · rw [List.take_append_drop]
    iexact Hbytes
  ihave Hsplit := (pointsToBytes_append memId addr
    (bytes.take n) (bytes.drop n)).mp $$ Hbytes'
  have haddr : addr + UInt32.ofNat (bytes.take n).length =
      addr + UInt32.ofNat n := by rw [hlen]
  ihave Hsplit' : (iprop% pointsToBytes memId addr (bytes.take n) ∗
      pointsToBytes memId (addr + UInt32.ofNat n) (bytes.drop n)) $$ [Hsplit]
  · rw [← haddr]
    iexact Hsplit
  iexact Hsplit'

end Wasm.SepLogic
