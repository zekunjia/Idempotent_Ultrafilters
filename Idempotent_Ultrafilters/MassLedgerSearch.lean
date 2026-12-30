module

public import Idempotent_Ultrafilters.MassLedgerSearchGround
public import Idempotent_Ultrafilters.MassLedgerSearchTransfer
public import Idempotent_Ultrafilters.MassShiftTrace

/-! # Simultaneous couplings from a recurrent board law and its comparison records -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter Words Law.Orbit Demand Sample.MenuTable
open scoped Classical

set_option synthInstance.maxSize 512

variable {N : Set V} {B P : V} {μ : ProbabilityMeasure (Board N B)}
  {s : ℕ → Member B} {A X : Set ℕ} {c : Word ↪ ℕ} {u : ℕ → ℕ}

/-- A successful record covers both columns of the requested finite prefix.
The registry need not constrain any of the other columns. -/
theorem lower (h : TransitiveZF N) (d : Book μ P) (g : Member (masks N))
    {b : V} {k n : ℕ} (hb : b ∈ P)
    (fit : Fits X (mark (fun i => (s i).val) A) g.val b k n) :
    frac k k ≤ μ.val.real (event s (origin h) g X k n) := by
  obtain ⟨kb,nb,cov,eq⟩ := fit
  have a := d.sound b hb
  rw [kb,nb] at a
  refine a.le.trans (measureReal_mono ?_ (measure_ne_top μ.toMeasure _))
  rintro y ⟨i,hi,ki,iu,r⟩
  rw [kb] at ki
  refine ⟨i,hi,ki,(eq i hi).mp iu,fun j hj => ?_⟩
  have both := cov j hj
  simp only [mark,leftPart_pair] at both
  exact ⟨r _ _ both.1,r _ _ both.2⟩

theorem fixed_pair (h : TransitiveZF N) (d : Book μ P)
    (same : ∀ g, μ.map (side g) = μ.map (side (origin h)))
    (shifts : ∀ {J : Set ℕ} (hj : J ∈ reals N), ∀ᵐ b ∂μ.val, ∀ i : ℕ,
      side (shift hj) b (.inl i) =
        (side (origin h) b (.inl i) ^^ Decidable.decide (i ∈ J)))
    {l : ℕ} {J : Set ℕ} (hj : J ∈ reals N)
    (fit : FitsAt P X (mark (fun i => (s i).val) A) u l (real J)) :
    let π := μ.map (pairScan c s (origin h) (shift hj))
    π.map Prod.fst = (μ.map (side (origin h))).map (scan c s) ∧
    π.map Prod.snd = (μ.map (side (origin h))).map (scan c s) ∧
    (∀ i, c i < l → ∀ᵐ z ∂π.toMeasure, z ∈ atMask (c ⁻¹' A) i) ∧
    ∀ k < l, 1 - 1 / ((k : ℝ) + 1) ≤ π.toMeasure.real (demand X k (u k)) := by
  obtain ⟨aeq,paid⟩ := fit
  let f := pairScan c s (origin h) (shift hj)
  have mf := pair_measurable c s (origin h) (shift hj)
  refine ⟨?_,?_,fun i hi => ?_,fun k hk => ?_⟩
  · rw [Law.Cube.map_map μ measurable_fst mf,Law.Cube.map_map μ (scan_measurable _ _)
      (side_measurable _)]
    rfl
  · rw [Law.Cube.map_map μ measurable_snd mf,
      ← same (shift hj),
      Law.Cube.map_map μ (scan_measurable _ _) (side_measurable _)]
    rfl
  · apply (ae_map_iff mf.aemeasurable (closed_atMask _ _).measurableSet).mpr
    filter_upwards [shifts hj] with y ey
    change (side (origin h) y (.inl (c i)) ^^ side (shift hj) y (.inl (c i))) = bits (c ⁻¹' A) i
    have cancel (x z : Bool) : (x ^^ (x ^^ z)) = z := by cases x <;> cases z <;> rfl
    rw [ey, cancel]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,bits_true]
    have e := aeq _ hi
    by_cases m : c i ∈ A <;> simpa [mark,rightPart_pair,nat_inj.eq_iff,m] using e
  · obtain ⟨b,hb,fit⟩ := paid k hk
    have bound := lower (s := s) h d (shift hj) hb fit
    rw [frac_diag] at bound
    change _ ≤ (μ.val.map f).real (demand X k (u k))
    rw [measureReal_def,Measure.map_apply mf (closed_demand _ _ _).measurableSet]
    exact bound

theorem partialPairs (h : TransitiveZF N) (d : Book μ P)
    (same : ∀ g, μ.map (side g) = μ.map (side (origin h)))
    (shifts : ∀ {J : Set ℕ} (hj : J ∈ reals N), ∀ᵐ b ∂μ.val, ∀ i : ℕ,
      side (shift hj) b (.inl i) =
        (side (origin h) b (.inl i) ^^ Decidable.decide (i ∈ J)))
    (ok : ∀ n, check (masks N) P n X (mark (fun i => (s i).val) A) u) :
    PartialPairs ((μ.map (side (origin h))).map (scan c s)) (c ⁻¹' A) X c u := by
  intro l
  obtain ⟨g,hg,aeq,paid⟩ := all_checks.mp ok l
  obtain ⟨J,rfl⟩ := subset_omega_iff.mp (mem_masks.mp hg).2
  have hj : J ∈ reals N := (mem_masks.mp hg).1
  exact ⟨_,fixed_pair h d same shifts (s := s) (l := l) hj ⟨aeq,paid⟩⟩

open Collapse

theorem simultaneous {M D : Set V} {K : V} {G : Set (Collapse.P K)}
    {v : Mixed.Family} {R : Set ℕ} {Paid : V → ℕ → Prop}
    (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (r : BranchReflection N v R) (m : Intermediate e h G N)
    (inc : N ⊆ (site h e.height).ext G) (free : Mixed.FreeOn (reals N) v)
    (mb : B ∈ N) (same : ∀ g, μ.map (side g) = μ.map (side (origin m.zf)))
    (shifts : ∀ {J : Set ℕ} (hj : J ∈ reals N), ∀ᵐ b ∂μ.val, ∀ i : ℕ,
      side (shift hj) b (.inl i) =
        (side (origin m.zf) b (.inl i) ^^ Decidable.decide (i ∈ J)))
    (recur : Recurrent μ v) (comparisons : Comparisons μ Paid) :
    Simultaneous ((site h e.height).ext G) R (μ.map (side (origin m.zf))) := by
  obtain ⟨P,d⟩ := book_exists m.zf mb comparisons
  intro c s ms A ha X hx sx xi
  obtain ⟨u,mu,ok⟩ := reflect_checks e h hc hg r m inc mb d.inside
    (fun _ hy _ mt ht => ground m.zf mb recur d hy (free.subset hy) mt ht)
    ms (fun i => (s i).property) ha hx sx xi
  exact ⟨u,mu,(partialPairs (s := s) m.zf d same shifts ok).glue⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
