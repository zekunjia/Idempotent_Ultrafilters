module

public import Idempotent_Ultrafilters.GalvinTerms
public import Idempotent_Ultrafilters.GalvinFusion

/-! # Deciding a family simultaneously at finite stems -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Galvin
open Set

variable {F : Mixed.Family} {s Y A B : Set ℕ}

theorem Accept.restrict (ht : Accept M F s A) (hb : B ⊆ A) : Accept M F s B :=
  fun E he e i => ht E he (e.trans hb) i

theorem Reject.restrict (ht : Reject M F s A) (hb : B ⊆ A) : Reject M F s B :=
  fun E he e i => ht E he (e.trans hb) i

theorem rest_mem (h : TransitiveZF M) (hy : Y ∈ reals M) (hs : s.Finite) :
    rest Y s ∈ reals M := by
  have a : RealTerm M (fun _ : Env 0 => Y) := Term.param hy
  have b : RealTerm M (fun _ : Env 0 => s) := Term.param (Two.finite_real h hs)
  exact (rest_term h a b).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem rest_inf (hi : Y.Infinite) (hs : s.Finite) : (rest Y s).Infinite := by
  obtain ⟨n,hn⟩ := hs.bddAbove
  apply (hi.sdiff (finite_Iic n)).mono
  intro j hj
  exact ⟨hj.1,fun _ him => lt_of_le_of_lt (hn him) (lt_of_not_ge hj.2)⟩

theorem Uniform.decide (hd : Uniform M F Y) (hs : s.Finite) (he : s ⊆ Y) :
    Accept M F s (rest Y s) ∨ Reject M F s (rest Y s) := by
  obtain ⟨B,_,_,hb,hh⟩ := hd s hs he
  have e : rest Y s ⊆ B := fun _ hj => hh _ hj.1 hj.2
  exact hb.imp (fun a => a.restrict e) (fun b => b.restrict e)

theorem uniformize (h : TransitiveZF M) (hc : DependentChoice M)
    (hf : family F ∈ M) (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ Y ∈ reals M, Y ⊆ A ∧ Y.Infinite ∧ Uniform M F Y := by
  apply stem_fusion h hc (fun s B => Accept M F s B ∨ Reject M F s B) _ _ _ ha hi
  · intro k a b x y
    exact (accept_def h hf x y).or (reject_def h hf x y)
  · intro s _ _ B _ _ t C _ e _
    exact t.imp (fun a => a.restrict e) (fun b => b.restrict e)
  · intro s _ _ B hb bi
    by_cases r : Reject M F s B
    · exact ⟨B,hb,Subset.rfl,bi,Or.inr r⟩
    unfold Reject at r
    push Not at r
    obtain ⟨C,hc,e,i,t⟩ := r
    exact ⟨C,hc,e,i,Or.inl t⟩

end Galvin

end Idempotent_Ultrafilters.Universe
