module

public import Idempotent_Ultrafilters.MassConstant

/-! # Uniform tails and continuity of a charge on slices of an event -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter
open scoped Topology symmDiff

variable {M : Set V} {X C B s : V} {w z : V → ℝ} {ε : ℝ}
  (h : TransitiveZF M) (alg : Algebra M X C)

include h alg in
theorem sandwich_tail (hw : Charge M X w) {a : ℕ → V}
    (ha : ∀ n, Stream C w (a n))
    (mono : ∀ n m, n ≤ m → ∀ i, readAt (a n) i ⊆ readAt (a m) i)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ≥ n, ∀ᶠ i in atTop, w (readAt (a m) i \ readAt (a n) i) < ε := by
  let R := Set.range fun n => volume w (a n)
  have bd : BddAbove R := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact ((ha n).bounds h alg hw).2
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_lt_csSup
    (show R.Nonempty from ⟨_,0,rfl⟩) (sub_lt_self (sSup R) he)
  filter_upwards [eventually_ge_atTop k] with n hn
  intro m hm
  have kn := (Below.of_subset h hw (mono k n hn)).mono h alg hw (ha k) (ha n)
  have ub : volume w (a m) ≤ sSup R := le_csSup bd ⟨m,rfl⟩
  have lt : volume w (a m) - volume w (a n) < ε := by linarith
  have e := ((ha m).tendsto h alg hw).sub ((ha n).tendsto h alg hw)
  filter_upwards [e.eventually (gt_mem_nhds lt)] with i hi
  rwa [hw.diff_of_subset h ((ha m).at_mem h alg i) ((ha n).at_mem h alg i) (mono n m hm i)]

include h alg in
theorem sandwich_finite (hw : Charge M X w) {ι : Type*} [Finite ι] {a : ι → ℕ → V}
    (ha : ∀ b n, Stream C w (a b n))
    (mono : ∀ b n m, n ≤ m → ∀ i, readAt (a b n) i ⊆ readAt (a b m) i)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ≥ n, ∀ᶠ i in atTop, ∀ b,
      w (readAt (a b m) i \ readAt (a b n) i) < ε := by
  have e := eventually_all.mpr (fun b => sandwich_tail h alg hw (ha b) (mono b) he)
  filter_upwards [e] with n hn
  exact fun m hm => eventually_all.mpr fun b => hn b m hm

namespace Stream

variable (hs : Stream C w s)
  (mb : B ∈ M) (hz : Charge M X z) (ez : ∀ A ∈ C, z A = w A)

include hs h alg mb hz ez in
theorem slice_dist (i j : ℕ) :
    dist (z (B ∩ readAt s i)) (z (B ∩ readAt s j)) ≤ w (readAt s i ∆ readAt s j) := by
  have mi := hs.at_mem h alg i
  have mj := hs.at_mem h alg j
  have m₁ := internal_inter h mb mi
  have m₂ := internal_inter h mb mj
  have mem : readAt s i ∆ readAt s j ∈ C := alg.join _
    (alg.diff _ (hs.2.1 i) _ (hs.2.1 j)) _ (alg.diff _ (hs.2.1 j) _ (hs.2.1 i))
  rw [Real.dist_eq,← ez _ mem]
  refine (hz.abs_sub_le h m₁ m₂).trans
    (hz.mono h (internal_symm h m₁ m₂) (internal_symm h mi mj) ?_)
  intro x hx
  simp only [mem_symm,ZFSet.mem_inter] at hx ⊢
  tauto

include hs h alg mb hz ez in
theorem slice_tendsto :
    Tendsto (fun i => z (B ∩ readAt s i)) atTop (𝓝 (volume z (Mass.meet (constant B) s))) := by
  simp only [volume,readAt_meet,readAt_constant]
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro δ hd
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hd
  obtain ⟨n,hn⟩ := hs.2.2 k
  refine ⟨n,fun i hi j hj => (hs.slice_dist h alg mb hz ez i j).trans_lt ((hn i hi j hj).trans ?_)⟩
  simpa only [frac,Nat.cast_one] using hk

include hs h alg mb hz ez in
theorem slice_bound {k n : ℕ}
    (hn : ∀ i ≥ n, ∀ j ≥ n, w (readAt s i ∆ readAt s j) < frac 1 k) :
    dist (volume z (Mass.meet (constant B) s)) (z (B ∩ readAt s n)) ≤ frac 1 k := by
  apply le_of_tendsto ((hs.slice_tendsto h alg mb hz ez).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact (hs.slice_dist h alg mb hz ez i n).trans (hn i hi n le_rfl).le

include hs h alg mb hz ez in
/-- The stream tail used to approximate the limiting volume is independent
of the extending charge. Pointwise convergence at a single approximant
therefore controls the whole slice. -/
theorem sandwich {ι : Type*} {l : Filter ι} {v : ι → V → ℝ}
    (ev : ∀ᶠ j in l, Charge M X (v j) ∧ ∀ A ∈ C, v j A = w A)
    (cv : ∀ A ∈ M, Tendsto (fun j => v j A) l (𝓝 (z A))) :
    Tendsto (fun j => volume (v j) (Mass.meet (constant B) s)) l
      (𝓝 (volume z (Mass.meet (constant B) s))) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  have third : 0 < δ / 3 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt third
  have bound : frac 1 k < δ / 3 := by simpa only [frac,Nat.cast_one] using hk
  obtain ⟨n,hn⟩ := hs.2.2 k
  have c := Metric.tendsto_nhds.mp (cv _ (internal_inter h mb (hs.at_mem h alg n))) _ third
  filter_upwards [ev,c] with j hj cj
  have a := hs.slice_bound h alg mb hj.1 hj.2 hn
  have b := hs.slice_bound h alg mb hz ez hn
  rw [dist_comm] at b
  refine lt_of_le_of_lt (dist_triangle _ (v j (B ∩ readAt s n)) _) ?_
  refine lt_of_le_of_lt (add_le_add a (dist_triangle _ (z (B ∩ readAt s n)) _)) ?_
  linarith

end Stream

end Idempotent_Ultrafilters.Universe.Mass
