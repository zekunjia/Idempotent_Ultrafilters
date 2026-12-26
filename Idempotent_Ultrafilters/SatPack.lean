module

public import Idempotent_Ultrafilters.InternalTruth

/-! # Canonical finite assignments on lists of variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

open Encodable Denumerable

def pack (l : List ℕ) (f : ℕ → ℕ) : ℕ :=
  encode ((List.range (l.sum + 1)).map fun i => if i ∈ l then f i else 0)

theorem lt_bound {l : List ℕ} {i : ℕ} (h : i ∈ l) : i < l.sum + 1 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | k
    · omega
    have := ih k
    omega

theorem mem_pr : PrimrecRel (fun l : List ℕ => fun i : ℕ => i ∈ l) :=
  Primrec.eq.exists_mem_list.of_eq fun _ _ => by simp

theorem pack_pr {α : Type} [Primcodable α] {l : α → List ℕ} (a : Primrec l)
    {f : α → ℕ → ℕ} (b : Primrec₂ f) : Primrec fun x => pack (l x) (f x) := by
  have d : Primrec₂ fun x i => if i ∈ l x then f x i else 0 :=
    (Primrec.ite (mem_pr.comp (a.comp Primrec.fst) Primrec.snd) b (Primrec.const 0)).to₂
  exact Primrec.encode.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_sum a))) d)

theorem pack_congr {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ l, f i = g i) :
    pack l f = pack l g := by
  unfold pack
  apply congrArg encode
  apply List.map_congr_left
  intro i _
  by_cases z : i ∈ l
  · rw [h _ z]
  simp [z]

theorem pack_get (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (h : i ∈ l) :
    (ofNat (List ℕ) (pack l f)).getI i = f i := by
  unfold pack
  rw [ofNat_encode,List.getI_eq_getElem _ (by simpa using lt_bound h)]
  simp [h]

theorem pack_out (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (h : i ∉ l) :
    (ofNat (List ℕ) (pack l f)).getI i = 0 := by
  unfold pack
  rw [ofNat_encode]
  by_cases b : i < l.sum + 1
  · rw [List.getI_eq_getElem _ (by simpa using b)]
    simp [h]
  rw [List.getI_eq_getElem?_getD,List.getElem?_eq_none (by simpa using Nat.le_of_not_lt b)]
  rfl

end Idempotent_Ultrafilters.Higher.Internal.SatLang
