module

public import Idempotent_Ultrafilters.RawReduction

/-! # Reading a ground ideal along a generic family of upper endpoints -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set Binary

def idealRead (M : Set V) (J : Mixed.Family) (G : Set (Reservoir M)) : Mixed.Family :=
  {A ∈ reals M | ∃ C ∈ genericFamily G, (high ⁻¹' C) \ A ∈ J}

namespace EndpointIdeal

variable {M : Set V} {J : Mixed.Family} {G : Set (Reservoir M)} {A B C : Set ℕ}

theorem read_disjoint (e : EndpointIdeal M J) (h : TransitiveZF M)
    (hg : Generic G) (ha : A ∈ J) : A ∉ idealRead M J G := by
  rintro ⟨_,D,hd,he⟩
  have hr := (hg.free h).subset hd
  have hm : high ⁻¹' D ∈ J := by
    apply e.downward _ (preimage_real h (high_mem h) hr) _ (e.union _ ha _ he)
    intro n hn
    exact or_iff_not_imp_left.mpr fun hu => ⟨hn,hu⟩
  obtain ⟨p,_,rfl⟩ := hd
  exact p.inf ((e.finite _ hr).mp hm)

theorem refines (e : EndpointIdeal M J) (h : TransitiveZF M)
    (hc : C ∈ reals M) (ha : A ∈ reals M)
    (he : (high ⁻¹' C) \ B ∈ J) (hs : B ⊆ high ⁻¹' A) : (C \ A).Finite := by
  have hr := diff_real h hc ha
  apply (e.finite _ hr).mp
  apply e.downward _ (preimage_real h (high_mem h) hr) _ he
  exact fun _ hn => ⟨hn.1,fun hb => hn.2 (hs hb)⟩

/-- Each prescribed set or its complement contains, modulo the ideal, a
cylinder of upper endpoints from the generic family. -/
theorem read_either (e : EndpointIdeal M J) (h : TransitiveZF M) (hg : Generic G)
    (ha : A ∈ reals M) : A ∈ idealRead M J G ∨ Aᶜ ∈ idealRead M J G := by
  let P (C : Set ℕ) := (high ⁻¹' C) \ A ∈ J ∨ (high ⁻¹' C) \ Aᶜ ∈ J
  have test {B : Set ℕ} (hb : B ∈ reals M) :
      Definable M (fun v : Env 1 => (high ⁻¹' asReal (v 0)) \ B ∈ J) := by
    have b : RealTerm M (fun _ : Env 1 => B) := Term.param hb
    have d := diffReal h (preimage_term h (high_mem h) ((first M 0).toReal h)) b
    exact (d.mem (Term.param e.internal)).congr fun _ _ => mem_family
  have dense (p : Reservoir M) : ∃ q ≤ p, P q.val := by
    let B := high ⁻¹' p.val ∩ A
    have hb : B ∈ reals M := inter_mem_reals h (preimage_real h (high_mem h) p.mem) ha
    by_cases hn : B ∈ J
    · exact ⟨p,le_rfl,Or.inr (by simpa [B,sdiff_eq] using hn)⟩
    obtain ⟨D,hd,hi,he⟩ := e.basis B hb hn
    refine ⟨⟨D,hd,hi⟩,e.refines h hd p.mem he inter_subset_left,Or.inl ?_⟩
    exact e.downward _ (diff_real h (preimage_real h (high_mem h) hd) ha) _ he
      (fun _ hn => ⟨hn.1,fun hh => hn.2 hh.2⟩)
  have hca := compl_mem_reals h ha
  obtain ⟨p,hp,hp'⟩ := hg.hit h P ((test ha).or (test hca)) dense
  have hm : p.val ∈ genericFamily G := ⟨p,hp,rfl⟩
  exact hp'.imp (fun he => ⟨ha,_,hm,he⟩) (fun he => ⟨hca,_,hm,he⟩)

theorem read_free (e : EndpointIdeal M J) (h : TransitiveZF M) (hg : Generic G) :
    Mixed.FreeOn (reals M) (idealRead M J G) := by
  have hf := hg.free h
  refine ⟨fun _ ha => ha.1,⟨univ_real h,_,hf.univ,by simpa using e.empty⟩,
    e.read_disjoint h hg e.empty,?_,?_,fun _ ha => e.read_either h hg ha,?_⟩
  · rintro A B ⟨_,C,hc,he⟩ hb hs
    exact ⟨hb,C,hc,e.downward _ (diff_real h (preimage_real h (high_mem h) (hf.subset hc)) hb)
      _ he (fun _ hn => ⟨hn.1,fun ha => hn.2 (hs ha)⟩)⟩
  · rintro A B ⟨ha,C,hc,he⟩ ⟨hb,D,hd,hd'⟩
    have hu := hf.inter hc hd
    have hr := inter_mem_reals h ha hb
    refine ⟨hr,_,hu,e.downward _ (diff_real h
      (preimage_real h (high_mem h) (hf.subset hu)) hr) _ (e.union _ he _ hd') ?_⟩
    intro n hn
    by_cases hna : n ∈ A
    · exact Or.inr ⟨hn.1.2,fun hnb => hn.2 ⟨hna,hnb⟩⟩
    · exact Or.inl ⟨hn.1.1,hna⟩
  · intro n
    have sing (i : ℕ) : {i} ∈ reals M := by
      have he : ({i} : Set ℕ) = {j | i ≤ j} \ {j | i+1 ≤ j} := by ext j; simp; omega
      rw [he]
      exact diff_real h (tail_mem_reals h _) (tail_mem_reals h _)
    apply e.read_disjoint h hg
    apply e.downward _ (sing n) _ ((e.finite _ (sing (high n))).mpr (finite_singleton _))
    exact singleton_subset_iff.mpr rfl

theorem read_high (e : EndpointIdeal M J) (h : TransitiveZF M) (hg : Generic G)
    (ha : A ∈ reals M) : high ⁻¹' A ∈ idealRead M J G ↔ A ∈ genericFamily G := by
  constructor
  · rintro ⟨_,C,hc,he⟩
    have hs := e.refines h ((hg.free h).subset hc) ha he Subset.rfl
    obtain ⟨p,hp,rfl⟩ := hc
    exact hg.contains hp ha hs
  · exact fun hx => ⟨preimage_real h (high_mem h) ha,A,hx,by simpa using e.empty⟩

theorem read_low (e : EndpointIdeal M J) (h : TransitiveZF M) (hg : Generic G)
    (ha : A ∈ reals M) : low ⁻¹' A ∈ idealRead M J G ↔ A ∈ genericFamily G := by
  have pull {B : Set ℕ} (hb : B ∈ reals M) (hy : B ∈ genericFamily G) :
      low ⁻¹' B ∈ idealRead M J G := by
    have hp := preimage_real h (low_mem h) hb
    have hz := e.agree B hb
    rw [Set.symmDiff_def] at hz
    exact ⟨hp,B,hy,e.downward _ (diff_real h (preimage_real h (high_mem h) hb) hp)
      _ hz subset_union_left⟩
  refine ⟨fun hy => (hg.free h).either A ha |>.resolve_right fun hn => ?_,pull ha⟩
  have hf := e.read_free h hg
  exact hf.empty (by simpa using hf.inter hy (pull (compl_mem_reals h ha) hn))

/-- A set is positive precisely when some generic read contains it. -/
theorem read_positive (e : EndpointIdeal M J) (h : TransitiveZF M) (hm : M.Countable)
    (ha : A ∈ reals M) :
    A ∉ J ↔ ∃ G : Set (Reservoir M), Generic G ∧ A ∈ idealRead M J G := by
  constructor
  · intro hn
    obtain ⟨C,hc,hi,he⟩ := e.basis _ ha hn
    let p : Reservoir M := ⟨C,hc,hi⟩
    obtain ⟨G,hg,hp⟩ := exists_generic hm p
    exact ⟨G,hg,ha,C,⟨p,hp,rfl⟩,he⟩
  · rintro ⟨G,hg,hx⟩ hn
    exact e.read_disjoint h hg hn hx

/-- The cylinder test is equivalent to truth on the whole cone. This also
holds for a finite base, where the cone is empty. -/
theorem read_iff (e : EndpointIdeal M J) (h : TransitiveZF M) (hm : M.Countable)
    (ha : A ∈ reals M) (hc : C ∈ reals M) :
    (high ⁻¹' C) \ A ∈ J ↔ ∀ G : Set (Reservoir M), Generic G →
      C ∈ genericFamily G → A ∈ idealRead M J G := by
  refine ⟨fun he _ _ hy => ⟨ha,C,hy,he⟩,fun ht => ?_⟩
  by_contra hn
  have hr := preimage_real h (high_mem h) hc
  obtain ⟨G,hg,hy⟩ := (e.read_positive h hm (diff_real h hr ha)).mp hn
  have hf := e.read_free h hg
  have he := (e.read_high h hg hc).mp (hf.upward hy hr sdiff_subset)
  obtain ⟨_,hw,hw'⟩ := free_disjoint hf hy (ht G hg he)
  exact hw.2 hw'

theorem read_open (e : EndpointIdeal M J) (h : TransitiveZF M)
    {k : ℕ} {a : Env k → Set ℕ} (ha : RealTerm M a) :
    OpenTest M (fun v G => a v ∈ idealRead M J G) := by
  refine ⟨fun v c => (high ⁻¹' asReal c) \ a v ∈ J,?_,?_⟩
  · have d := diffReal h (preimage_term h (high_mem h) ((first M k).toReal h)) ha.weaken
    exact (d.mem (Term.param e.internal)).congr fun _ _ => mem_family
  · intro v hv G _
    simp only [asReal_real]
    constructor
    · rintro ⟨_,_,⟨p,hp,rfl⟩,he⟩
      exact ⟨p,hp,he⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨ha.closed v hv,p.val,⟨p,hp,rfl⟩,he⟩

theorem read_value (e : EndpointIdeal M J) (h : TransitiveZF M) :
    ∃ x ∈ M, ∀ G, Generic G → (reservoirSite h).value G x = family (idealRead M J G) := by
  obtain ⟨x,hx,he⟩ := represent h (Q := fun A G => A ∈ idealRead M J G)
    (e.read_open h ((first M 0).toReal h))
  refine ⟨x,hx,fun G hg => ?_⟩
  rw [he G hg]
  congr 1
  exact Set.ext fun _ => and_iff_right_of_imp fun ha => ha.1

theorem read_name (e : EndpointIdeal M J) (h : TransitiveZF M) :
    ∃ x ∈ M, ∀ G, Generic G → readFamily h x G = idealRead M J G := by
  obtain ⟨x,hx,he⟩ := e.read_value h
  refine ⟨x,hx,fun G hg => ?_⟩
  ext A
  change real A ∈ (reservoirSite h).value G x ↔ _
  rw [he G hg,mem_family]

end EndpointIdeal

end Idempotent_Ultrafilters.Universe
