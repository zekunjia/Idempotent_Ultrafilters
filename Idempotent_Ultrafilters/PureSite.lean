module

public import Idempotent_Ultrafilters.MathiasHereditaryBase
public import Idempotent_Ultrafilters.UniverseMarginals

/-!
# Mathias forcing with a prescribed family of reservoirs

The site uses exactly the same ordered-pair codes and extension order
as unrestricted Mathias forcing. For a free ultrafilter the conditions
fitting any infinite set form a filter, whether or not it is generic.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Mathias Set

abbrev Cond (M : Set V) (w : Mixed.Family) := {p : Mathias.Condition M // p.A ∈ w}

variable {M : Set V} {w : Mixed.Family} {X : Set ℕ}

theorem carrier (h : TransitiveZF M) (hw : family w ∈ M) :
    ∃ C ∈ M, ∀ z, z ∈ C ↔ ∃ p : Cond M w, Mathias.code p.val = z := by
  have test : Definable M fun v : Env 1 =>
      ∃ s ∈ family (reals M), ∃ A ∈ family w, ZFSet.pair s A = v 0 := by
    apply Tower.bex h (Term.param (reals_mem h))
    apply Tower.bex h (Term.param hw)
    exact ((first M 1).weaken.pair (first M 2) h).eq (first M 0).weaken.weaken
  obtain ⟨C,hC,eC⟩ := test.separate h (Mathias.site h).inside
  refine ⟨C,hC,?_⟩
  intro z
  rw [eC]
  constructor
  · rintro ⟨hz,s,_,A,hA,e⟩
    obtain ⟨p,rfl⟩ := ((Mathias.site h).elements _).mp hz
    have eq : A = real p.A := (ZFSet.pair_inj.mp e).2
    rw [eq] at hA
    exact ⟨⟨p,mem_family.mp hA⟩,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨(Mathias.site h).point p.val,_,mem_family.mpr (Two.finite_real h p.val.fin),
      _,mem_family.mpr p.property,rfl⟩

noncomputable def site (h : TransitiveZF M) (hw : family w ∈ M) : Site M (Cond M w) where
  carrier := (carrier h hw).choose
  code p := Mathias.code p.val
  inj := fun _ _ e => Subtype.ext ((Mathias.site h).inj e)
  inside := (carrier h hw).choose_spec.1
  elements := (carrier h hw).choose_spec.2
  refines := (Mathias.site h).refines
  law p q := (Mathias.site h).law p.val q.val
  test := (Mathias.site h).test

def through (M : Set V) (w : Mixed.Family) (X : Set ℕ) :=
  {p : Cond M w | Mathias.Fits p.val X}

theorem tail (h : TransitiveZF M) (hf : Mixed.FreeOn (reals M) w) (n : ℕ) : Ioi n ∈ w := by
  obtain ⟨A,ha,e⟩ := free_avoid hf (fun i => {i}) (n+1)
    (fun i _ => Two.finite_real h (finite_singleton i)) (fun i _ => hf.free i)
  apply hf.upward ha (tail_mem_reals h (n+1))
  intro i hi
  exact show n+1 ≤ i from le_of_not_gt fun lt => e i hi i lt rfl

theorem through_stem (h : TransitiveZF M) (hf : Mixed.FreeOn (reals M) w)
    (X : Set ℕ) (n : ℕ) : ∃ p ∈ through M w X, p.val.s = X ∩ Iic n := by
  have hi : (Ioi n).Infinite := by
    intro fin
    obtain ⟨b,hb⟩ := fin.bddAbove
    have e := hb (show n+b+1 ∈ Ioi n from show n < n+b+1 by omega)
    omega
  have lt : ∀ i ∈ X ∩ Iic n, ∀ j ∈ Ioi n, i < j :=
    fun _ he _ hj => lt_of_le_of_lt he.2 hj
  have hw := tail h hf n
  refine ⟨⟨⟨_,(finite_Iic n).subset inter_subset_right,_,hf.subset hw,hi,lt⟩,hw⟩,
    ⟨inter_subset_left,?_⟩,rfl⟩
  intro i ei
  rcases le_or_gt i n with e | e
  · exact Or.inl ⟨ei,e⟩
  · exact Or.inr e

theorem through_filter (h : TransitiveZF M) (hf : Mixed.FreeOn (reals M) w)
    (hi : X.Infinite) : IsFilter (through M w X) := by
  obtain ⟨p,hp,_⟩ := through_stem h hf X 0
  refine ⟨⟨p,hp⟩,?_,?_⟩
  · intro q r hq he
    exact ⟨he.1.trans hq.1,hq.2.trans (union_subset he.2.1 (he.2.2.trans subset_union_right))⟩
  · intro q r hq hr
    have hs := union_subset hq.1 hr.1
    have hfin := q.val.fin.union r.val.fin
    have he : X \ (q.val.s ∪ r.val.s) ⊆ q.val.A ∩ r.val.A := by
      intro i e
      exact ⟨(hq.2 e.1).resolve_left (fun he => e.2 (Or.inl he)),
        (hr.2 e.1).resolve_left (fun he => e.2 (Or.inr he))⟩
    have lt : ∀ i ∈ q.val.s ∪ r.val.s, ∀ j ∈ q.val.A ∩ r.val.A, i < j := by
      rintro i (e | e) j hj
      · exact q.val.lt i e j hj.1
      · exact r.val.lt i e j hj.2
    have hw := hf.inter q.property r.property
    refine ⟨⟨⟨_,hfin,_,hf.subset hw,(hi.sdiff hfin).mono he,lt⟩,hw⟩,⟨hs,?_⟩,
      ⟨subset_union_left,hs.trans hq.2,inter_subset_left⟩,
      ⟨subset_union_right,hs.trans hr.2,inter_subset_right⟩⟩
    intro i hy
    by_cases e : i ∈ q.val.s ∪ r.val.s
    · exact Or.inl e
    · exact Or.inr (he ⟨hy,e⟩)

end Idempotent_Ultrafilters.Universe.Pure
