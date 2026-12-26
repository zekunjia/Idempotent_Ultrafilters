module

public import Idempotent_Ultrafilters.MathiasFusion
public import Idempotent_Ultrafilters.MathiasHereditary
public import Idempotent_Ultrafilters.GalvinLemma

/-!
# Pure refinement to a strong sweep

For a fixed substem, fuse the reservoirs and use the finite-pattern
dichotomy on the resulting uniform witnesses. Any dense-set extension
contradicts the avoiding alternative. There are only finitely many
substems, and all previously secured witnesses survive further thinning.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V} {D : V}

private theorem shrink {B Z u : Set ℕ} (sub : B ⊆ Z)
    (hw : u ∈ witnesses M D Z) : u ∈ witnesses M D B := by
  obtain ⟨hu,q,hq,eq,tail⟩ := hw
  exact ⟨hu,q,hq,eq,fun j hj => tail j (sub hj)⟩

private theorem one_sweep (h : TransitiveZF M) (hc : DependentChoice M)
    (hd : D ∈ M) (he : ForcingName.Dense {q : Condition M | code q ∈ D})
    (p : Condition M) {t : Set ℕ} (ht : t ⊆ p.s) :
    ∃ Y ∈ reals M, Y ⊆ p.A ∧ Y.Infinite ∧ Galvin.Accept M (witnesses M D Y) t Y := by
  obtain ⟨Z,hz,sub,zi,uniform⟩ := fuse h hc hd p ht
  have tf := p.fin.subset ht
  have hf := witness_section h hd hz (Two.finite_real h tf)
  obtain ⟨Y,hy,yz,yi,choice⟩ := Galvin.thin h hc hf hz zi
  have ya := yz.trans sub
  rcases choice with avoid|acc
  · have lt : ∀ i ∈ t, ∀ j ∈ Y, i < j := fun _ hi _ hj => p.lt _ (ht hi) _ (ya hj)
    let r : Condition M := ⟨t,tf,Y,hy,yi,lt⟩
    obtain ⟨q,hq,le⟩ := he r
    let s := q.s \ t
    have fs : s.Finite := q.fin.subset sdiff_subset
    have sy : s ⊆ Y := fun _ hi => (le.2.1 hi.1).resolve_left hi.2
    have eq : q.s = t ∪ s := by
      refine Subset.antisymm ?_ (union_subset le.1 sdiff_subset)
      intro i hi
      by_cases e : i ∈ t
      · exact Or.inl e
      · exact Or.inr ⟨hi,e⟩
    rcases uniform s fs (sy.trans yz) with hw|fail
    · exact (avoid s fs sy ⟨Two.finite_real h fs,hw⟩).elim
    · have qz : q.A ⊆ Z := le.2.2.trans yz
      exact (q.inf ((fail q hq eq).subset (fun _ hi => ⟨hi,qz hi⟩))).elim
  · refine ⟨Y,hy,ya,yi,?_⟩
    intro E hE e i
    obtain ⟨n,hw⟩ := acc E hE e i
    rw [empty_union] at hw
    exact ⟨n,shrink yz hw.2⟩

theorem pure_sweep (h : TransitiveZF M) (hc : DependentChoice M) (D : V)
    (hd : D ∈ M) (he : ForcingName.Dense {q : Condition M | code q ∈ D}) (p : Condition M) :
    ∃ q ≤ p, q.s = p.s ∧ StrongSweep M D q := by
  have many (L : Set (Set ℕ)) (hl : L.Finite) (sub : ∀ t ∈ L, t ⊆ p.s) :
      ∃ Y ∈ reals M, Y ⊆ p.A ∧ Y.Infinite ∧
        ∀ t ∈ L, Galvin.Accept M (witnesses M D Y) t Y := by
    induction L, hl using Set.Finite.induction_on with
    | empty => exact ⟨p.A,p.mem,Subset.rfl,p.inf,by simp⟩
    | @insert t L _ _ ih =>
      obtain ⟨B,hb,ba,bi,all⟩ := ih fun u hu => sub u (Or.inr hu)
      let r : Condition M :=
        ⟨p.s,p.fin,B,hb,bi,fun i hi j hj => p.lt i hi j (ba hj)⟩
      obtain ⟨Y,hy,yb,yi,acc⟩ := one_sweep h hc hd he r (sub t (mem_insert _ _))
      refine ⟨Y,hy,yb.trans ba,yi,?_⟩
      rintro u (rfl | hu)
      · exact acc
      intro E hE e i
      obtain ⟨n,hw⟩ := all u hu E hE (e.trans yb) i
      exact ⟨n,shrink yb hw⟩
  obtain ⟨Y,hy,ya,yi,all⟩ := many _ p.fin.powerset (fun _ ht => ht)
  exact ⟨⟨p.s,p.fin,Y,hy,yi,fun i hi j hj => p.lt i hi j (ya hj)⟩,
    ⟨Subset.rfl,subset_union_left,ya⟩,rfl,fun t ht => all t ht⟩

theorem strong_sweep (h : TransitiveZF M) (hc : DependentChoice M) (D : V)
    (hd : D ∈ M) (he : ForcingName.Dense {q : Condition M | code q ∈ D}) (p : Condition M) :
    ∃ q ≤ p, StrongSweep M D q := by
  obtain ⟨q,le,_,hs⟩ := pure_sweep h hc D hd he p
  exact ⟨q,le,hs⟩

end Idempotent_Ultrafilters.Universe.Mathias
