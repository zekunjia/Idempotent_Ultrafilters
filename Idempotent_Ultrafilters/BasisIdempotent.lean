module

public import Idempotent_Ultrafilters.BasisTower
public import Idempotent_Ultrafilters.BasisShortOrder
public import Idempotent_Ultrafilters.UniverseAlgebra
public import Idempotent_Ultrafilters.UniverseProduct

/-! # A parameter-free idempotent from an internally short real order

The well-order and all countable initial-segment computations are
interpreted in the given transitive model. The ambient ultrafilter
obtained by compactness serves only to prove the properties of the
family of internally accepted inputs.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Filter Bases

variable {M : Set V} {L : V} {R : OrderRel}

/-- The trace of a free idempotent on the internal reals is idempotent
provided that the trace itself is in the model. This last hypothesis
puts the outer return set back in the real sort. -/
theorem trace_idempotent (h : TransitiveZF M) {U : Ultrafilter ℕ} (hf : Free U)
    (hi : Idempotent U) {D : Mixed.Family} (md : family D ∈ M)
    (e : ∀ A ∈ reals M, A ∈ D ↔ A ∈ U) :
    Mixed.FreeOn (reals M) D ∧ Mixed.IdempotentOn (reals M) D := by
  have sub := domain h md
  refine ⟨⟨sub,(e _ (univ_real h)).mpr univ_mem,fun m => empty_notMem U.toFilter
    ((e _ (empty_real h)).mp m),?_,?_,?_,?_⟩,?_⟩
  · exact fun m n s => (e _ n).mpr (mem_of_superset ((e _ (sub m)).mp m) s)
  · exact fun m n => (e _ (inter_mem_reals h (sub m) (sub n))).mpr
      (inter_mem ((e _ (sub m)).mp m) ((e _ (sub n)).mp n))
  · intro A ma
    by_cases x : A ∈ U
    · exact Or.inl ((e _ ma).mpr x)
    · exact Or.inr ((e _ (compl_mem_reals h ma)).mpr (Ultrafilter.compl_mem_iff_notMem.mpr x))
  · exact fun n m => hf n ((e _ (sub m)).mp m)
  · intro A ma
    obtain ⟨s,t⟩ := shifts_mem h ma md
    rw [e _ ma,e _ t,hi A]
    exact iff_of_eq (congrArg (fun X : Set ℕ => X ∈ U)
      (Set.ext fun i => (e _ (s i)).symm))

namespace BasisOrder

theorem Scheme.common (r : Scheme M R) (h : TransitiveZF M) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧
      ∀ A ∈ reals M, A ∈ accepts M R ↔ A ∈ U := by
  let f (x : reals M) := lookup M R x.val
  have b (x : reals M) : Basis (f x) := (r.stage h _ x.property).least.1.1
  have dir (x y : reals M) : ∃ z, Below (f z) (f x) ∧ Below (f z) (f y) := by
    rcases r.tri x.property y.property with lt|eq|gt
    · exact ⟨y,(r.stage h _ y.property).least.1.2.2 _ lt,.refl _⟩
    · obtain rfl := Subtype.ext eq
      exact ⟨x,.refl _,.refl _⟩
    · exact ⟨x,.refl _,(r.stage h _ x.property).least.1.2.2 _ gt⟩
  obtain ⟨U,hf,hi,hu⟩ := common_basis b dir
  refine ⟨U,hf,hi,fun A ma => ?_⟩
  have st := r.stage h A ma
  have mem : row (lookup M R A) 0 ∈ U := hu ⟨A,ma⟩ 0
  rw [st.member ma]
  refine ⟨fun p => mem_of_superset mem (fun _ => p _),fun e => ?_⟩
  exact st.least.1.2.1.resolve_right fun no => Ultrafilter.compl_mem_iff_notMem.mp
    (mem_of_superset mem (show row (lookup M R A) 0 ⊆ Aᶜ from fun _ => no _)) e

theorem Scheme.idempotent (r : Scheme M R) (h : TransitiveZF M) :
    HasPlainIdempotent M := by
  obtain ⟨U,hf,hi,e⟩ := r.common h
  have d := accepts_plain h r
  have m := plain_mem h d
  obtain ⟨f,i⟩ := trace_idempotent h hf hi m e
  exact ⟨_,m,f,i,d⟩

end BasisOrder

/-- No fullness of the real sort, choice, dependent choice or countability
of the transitive model is required. The order code is non-strict;
only the formula defining its strict part is used in the final family. -/
theorem plain_of_short_order (h : TransitiveZF M) (hl : L ∈ M)
    (ho : ShortOrder M (family (reals M)) L)
    (hd : Mixed.PlainOrderOn (reals M)
      (fun A B => ZFSet.pair (real A) (real B) ∈ L ∧ A ≠ B)) :
    HasPlainIdempotent M :=
  (BasisOrder.scheme h hl ho hd).idempotent h

theorem no_witness_of_short_order (h : TransitiveZF M) (hl : L ∈ M)
    (ho : ShortOrder M (family (reals M)) L)
    (hd : Mixed.PlainOrderOn (reals M)
      (fun A B => ZFSet.pair (real A) (real B) ∈ L ∧ A ≠ B)) :
    ¬ HasWitness M :=
  (plain_of_short_order h hl ho hd).no_witness

end Idempotent_Ultrafilters.Universe
