module

public import Idempotent_Ultrafilters.SatPack

/-! # Extending an assignment at one variable -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

open Encodable Denumerable

def slotSet (s i : ℕ) : List ℕ := i :: List.range (ofNat (List ℕ) s).length

theorem slotSet_pr : Primrec₂ slotSet :=
  (Primrec.list_cons.comp Primrec.snd (Primrec.list_range.comp
    (Primrec.list_length.comp ((Primrec.ofNat (List ℕ)).comp Primrec.fst)))).to₂

def write (s i m : ℕ) :=
  pack (slotSet s i) fun j => if j = i then m else (ofNat (List ℕ) s).getI j

theorem write_pr {α : Type} [Primcodable α] {s i m : α → ℕ} (a : Primrec s)
    (b : Primrec i) (c : Primrec m) : Primrec fun x => write (s x) (i x) (m x) :=
  pack_pr (slotSet_pr.comp a b) (f := fun x j =>
    if j = i x then m x else (ofNat (List ℕ) (s x)).getI j)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (b.comp Primrec.fst)) (c.comp Primrec.fst)
      (Primrec.list_getI.comp ((Primrec.ofNat (List ℕ)).comp (a.comp Primrec.fst))
        Primrec.snd)).to₂

theorem get_write (s i m j : ℕ) :
    (ofNat (List ℕ) (write s i m)).getI j =
      if j = i then m else (ofNat (List ℕ) s).getI j := by
  unfold write
  by_cases h : j ∈ slotSet s i
  · exact pack_get _ _ _ h
  rw [pack_out _ _ _ h]
  simp only [slotSet,List.mem_cons,List.mem_range,not_or,not_lt] at h
  rw [ite_eq_right h.1,List.getI_eq_getElem?_getD,List.getElem?_eq_none h.2]
  rfl

end Idempotent_Ultrafilters.Higher.Internal.SatLang
