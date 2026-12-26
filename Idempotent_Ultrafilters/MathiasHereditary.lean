module

public import Idempotent_Ultrafilters.MathiasHereditaryTest
public import Idempotent_Ultrafilters.GalvinAbsolute

/-!
# Heredity of Mathias genericity from uniform stem thinning

The ground test asks only about infinite subsets in the ground. Its
finite-prefix witnesses pass to arbitrary infinite subsets by absoluteness.
Each such subset of a generic real therefore meets every ground dense set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V} {D : V} {p : Condition M} {Y : Set ℕ}

theorem witness_section (h : TransitiveZF M) (hd : D ∈ M) {B t : Set ℕ}
    (hB : B ∈ reals M) (ht : t ∈ reals M) :
    family {s ∈ reals M | t ∪ s ∈ witnesses M D B} ∈ M :=
  byRule h _ (witness_mem_def h hd (a := fun _ => B) (Term.param hB)
    (Ramp.join h (a := fun _ => t) (Term.param ht) ((first M 0).toReal h)))

theorem StrongSweep.absolute (hs : StrongSweep M D p) (h : TransitiveZF M)
    (hc : DependentChoice M) (hd : D ∈ M) {t E : Set ℕ} (ht : t ⊆ p.s)
    (he : E ⊆ p.A) (hi : E.Infinite) :
    ∃ q : Condition M, code q ∈ D ∧ Fits q (t ∪ E) := by
  have hF := witnesses_mem h hd p.mem
  have ht' := Two.finite_real h (p.fin.subset ht)
  obtain ⟨_,hw⟩ := Galvin.Accept.absolute h hc hF ht' p.mem (hs t ht) he hi
  exact from_witness ht he hw

theorem StrongSweep.subset (hs : StrongSweep M D p) (h : TransitiveZF M)
    (hc : DependentChoice M) (hd : D ∈ M) (hy : Y ⊆ p.s ∪ p.A) (hi : Y.Infinite) :
    ∃ q : Condition M, code q ∈ D ∧ Fits q Y := by
  have he : Y \ p.s ⊆ p.A := fun _ e => (hy e.1).resolve_left e.2
  have ht : Y ∩ p.s ⊆ p.s := inter_subset_right
  have e : Y ∩ p.s ∪ (Y \ p.s) = Y := by
    ext i
    simp only [mem_union,mem_inter_iff,mem_sdiff]
    tauto
  rw [← e]
  exact hs.absolute h hc hd ht he (hi.sdiff p.fin)

/-- All conditions consistent with a given infinite set, without requiring
that the set itself belong to the ground. -/
def through (M : Set V) (Y : Set ℕ) := {p : Condition M | Fits p Y}

theorem through_stem (h : TransitiveZF M) (Y : Set ℕ) (n : ℕ) :
    ∃ p ∈ through M Y, p.s = Y ∩ Iic n := by
  have ha : Ioi n ∈ reals M := tail_mem_reals h (n+1)
  have ht : ∀ i ∈ Y ∩ Iic n, ∀ j ∈ Ioi n, i < j :=
    fun _ hi _ hj => lt_of_le_of_lt hi.2 hj
  have hi : (Ioi n).Infinite := by
    intro hf
    obtain ⟨b,hb⟩ := hf.bddAbove
    have e := hb (show n+b+1 ∈ Ioi n from show n < n+b+1 by omega)
    omega
  refine ⟨⟨_,(finite_Iic n).subset inter_subset_right,_,ha,hi,ht⟩,
    ⟨inter_subset_left,?_⟩,rfl⟩
  intro i hi
  rcases le_or_gt i n with he | he
  · exact Or.inl ⟨hi,he⟩
  · exact Or.inr he

theorem through_path (h : TransitiveZF M) (Y : Set ℕ) : path (through M Y) = Y := by
  ext i
  constructor
  · rintro ⟨p,hp,hi⟩
    exact hp.1 hi
  · intro hi
    obtain ⟨p,hp,e⟩ := through_stem h Y i
    exact ⟨p,hp,e.symm ▸ show i ∈ Y ∩ Iic i from ⟨hi,le_refl i⟩⟩

theorem through_filter (h : TransitiveZF M) (hi : Y.Infinite) : IsFilter (through M Y) := by
  obtain ⟨p,hp,_⟩ := through_stem h Y 0
  refine ⟨⟨p,hp⟩,?_,?_⟩
  · intro q r hq he
    exact ⟨he.1.trans hq.1,hq.2.trans (union_subset he.2.1 (he.2.2.trans subset_union_right))⟩
  · intro q r hq hr
    have hs := union_subset hq.1 hr.1
    have hf := q.fin.union r.fin
    have he : Y \ (q.s ∪ r.s) ⊆ q.A ∩ r.A := by
      intro i e
      exact ⟨(hq.2 e.1).resolve_left (fun he => e.2 (Or.inl he)),
        (hr.2 e.1).resolve_left (fun he => e.2 (Or.inr he))⟩
    have ht : ∀ i ∈ q.s ∪ r.s, ∀ j ∈ q.A ∩ r.A, i < j := by
      rintro i (e | e) j hj
      · exact q.lt i e j hj.1
      · exact r.lt i e j hj.2
    refine ⟨⟨_,hf,_,inter_mem_reals h q.mem r.mem,(hi.sdiff hf).mono he,ht⟩,⟨hs,?_⟩,
      ⟨subset_union_left,hs.trans hq.2,inter_subset_left⟩,
      ⟨subset_union_right,hs.trans hr.2,inter_subset_right⟩⟩
    intro i hy
    by_cases e : i ∈ q.s ∪ r.s
    · exact Or.inl e
    · exact Or.inr (he ⟨hy,e⟩)

theorem through_generic (h : TransitiveZF M) (hc : DependentChoice M)
    (hd : ∀ D ∈ M, ForcingName.Dense {q : Condition M | code q ∈ D} →
      ∀ p, ∃ q ≤ p, StrongSweep M D q)
    {G : Set (Condition M)} (hg : (site h).GroundGeneric G) (hy : Y ⊆ path G) (hi : Y.Infinite) :
    (site h).GroundGeneric (through M Y) := by
  refine ⟨through_filter h hi,?_⟩
  intro D hD hden
  obtain ⟨T,ht,et⟩ := sweep_set h hD
  have ht' : ForcingName.Dense {q | (site h).code q ∈ T} := by
    intro p
    obtain ⟨q,hq,hs⟩ := hd D hD hden p
    exact ⟨q,(et q).mpr hs,hq⟩
  obtain ⟨p,hp,htp⟩ := hg.2 T ht ht'
  have hs := (et p).mp htp
  obtain ⟨q,hq,hf⟩ := hs.subset h hc hD (hy.trans (path_bounds hg.1 hp).2) hi
  exact ⟨q,hf,hq⟩

theorem hereditary (h : TransitiveZF M) (hc : DependentChoice M)
    (hd : ∀ D ∈ M, ForcingName.Dense {q : Condition M | code q ∈ D} →
      ∀ p, ∃ q ≤ p, StrongSweep M D q)
    {G : Set (Condition M)} (hg : (site h).GroundGeneric G) (hy : Y ⊆ path G) (hi : Y.Infinite) :
    ∃ H, (site h).GroundGeneric H ∧ path H = Y :=
  ⟨_,through_generic h hc hd hg hy hi,through_path h Y⟩

end Idempotent_Ultrafilters.Universe.Mathias
