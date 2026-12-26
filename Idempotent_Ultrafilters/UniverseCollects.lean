module

public import Idempotent_Ultrafilters.UniverseLogic

/-! # From collection and separation to replacement -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

/-- Collection for all first-order formulas with finite parameter tuples. -/
def Collects (M : Set V) :=
  ∀ n (φ : Formula (n+2)) (a : Fin n → V), (∀ i, a i ∈ M) →
    ∀ X ∈ M, (∀ u ∈ X, ∃ y ∈ M, Graph M φ a u y) →
      ∃ B ∈ M, ∀ u ∈ X, ∃ y ∈ B, Graph M φ a u y

variable {M : Set V}

/-- Collection supplies an upper bound; separation removes values not
in the image. Uniqueness ensures that no value of the image was missed. -/
theorem replaces_of_collects (ht : ∀ {x y : V}, x ∈ M → y ∈ x → y ∈ M)
    (hs : Separate M) (hc : Collects M) : Replaces M := by
  intro n φ a ha X hx hu
  obtain ⟨B,hb,hbound⟩ := hc n φ a ha X hx (fun u e => (hu u e).exists)
  let idx : Fin (n+2) → Fin (n+3) :=
    Fin.cons 1 (Fin.cons 0 fun i : Fin n => i.succ.succ.succ)
  let ψ : Formula (n+2) := ((Formula.mem 0 2).and (subst φ idx)).ex
  have arg (x y : V) :
      (Fin.cons x (Fin.cons y (Fin.cons X a)) : Fin (n+3) → V) ∘ idx =
        ForcingName.bind x y a := by
    funext i
    cases i using Fin.cases with
    | zero => simp [idx,ForcingName.bind]
    | succ i => cases i using Fin.cases <;> simp [idx,ForcingName.bind]
  have test (y : V) :
      ψ.sat M (Fin.cons y (Fin.cons X a)) ↔ ∃ x ∈ X, Graph M φ a x y := by
    simp only [ψ,Formula.sat,sat_subst,arg,Graph]
    constructor
    · rintro ⟨x,_,he,hxy⟩
      exact ⟨x,he,hxy⟩
    · rintro ⟨x,he,hxy⟩
      exact ⟨x,ht hx he,he,hxy⟩
  obtain ⟨C,hc',he⟩ := hs (n+1) ψ (Fin.cons X a) (Definable.cons_mem hx ha) B hb
  refine ⟨C,hc',fun y => ?_⟩
  rw [he,test]
  constructor
  · exact fun e => ⟨ht hb e.1,e.2⟩
  · rintro ⟨hy,x,hx',hxy⟩
    obtain ⟨z,hz,hxz⟩ := hbound x hx'
    have eq := (hu x hx').unique ⟨hy,hxy⟩ ⟨ht hb hz,hxz⟩
    exact ⟨eq.symm ▸ hz,x,hx',hxy⟩

end Idempotent_Ultrafilters.Universe
