module

public import Idempotent_Ultrafilters.MassSite

/-! # Constant streams densely approximate the event algebra completion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter
open scoped Topology symmDiff

variable {M : Set V} {X C s A : V} {w : V → ℝ}

noncomputable def constant (A : V) : V := omegaGraph fun _ => A

@[simp] theorem readAt_constant (A : V) (i : ℕ) : readAt (constant A) i = A :=
  readAt_graph (fun _ => A) i

theorem constant_term (h : TransitiveZF M) {k : ℕ} {a : Env k → V} (ha : Term M a) :
    Term M fun v => constant (a v) :=
  Term.graph_by h (F := fun v _ => a v) ha.weaken

theorem constant_mem (h : TransitiveZF M) (ha : A ∈ M) : constant A ∈ M :=
  (constant_term h (Term.param ha)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem constant_stream (h : TransitiveZF M) (_alg : Algebra M X C) (hw : Charge M X w)
    (ha : A ∈ C) : Stream C w (constant A) := by
  have aa : A ∆ A = ∅ := by ext z; simp [mem_symm]
  refine ⟨congrArg omegaGraph (funext fun i => (readAt_constant A i).symm),
    fun i => by rwa [readAt_constant],?_⟩
  intro k
  refine ⟨0,fun i _ j _ => ?_⟩
  rw [readAt_constant,readAt_constant,aa,hw.empty h]
  unfold frac
  positivity

@[simp] theorem volume_constant (w : V → ℝ) (A : V) :
    volume w (constant A) = w A := by
  have e : Tendsto (fun i => w (readAt (constant A) i)) atTop (𝓝 (w A)) := by
    simpa only [readAt_constant] using (tendsto_const_nhds (x := w A) (f := atTop (α := ℕ)))
  exact e.limUnder_eq

instance (d : Space M) : Nonempty d.P :=
  ⟨d.unpack.symm ⟨constant d.X,constant_mem d.model d.alg.space,
    constant_stream d.model d.alg d.charge d.alg.univ,
    by rw [volume_constant,d.charge.total]; exact zero_lt_one⟩⟩

namespace Stream

variable (a : Stream C w s) (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w)

include a h alg hw

/-- Any error bounded pointwise by the disagreement between the i-th
approximant and the running stream has vanishing limiting volume. -/
theorem error_tendsto {u : ℕ → V} (hu : ∀ i, Stream C w (u i))
    (sub : ∀ i j, readAt (u i) j ⊆ readAt s i ∆ readAt s j) :
    Tendsto (fun i => volume w (u i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨n,hn⟩ := a.2.2 k
  filter_upwards [eventually_ge_atTop n] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((hu i).bounds h alg hw).1]
  have bound : volume w (u i) ≤ frac 1 k := by
    apply le_of_tendsto ((hu i).tendsto h alg hw)
    filter_upwards [eventually_ge_atTop n] with j hj
    exact (hw.mono h ((hu i).at_mem h alg j)
      (internal_symm h (a.at_mem h alg i) (a.at_mem h alg j)) (sub i j)).trans
        (hn i hi j hj).le
  exact lt_of_le_of_lt bound (by simpa only [frac,Nat.cast_one] using hk)

theorem diff_constant :
    Tendsto (fun i => volume w (Mass.diff s (constant (readAt s i)))) atTop (𝓝 0) := by
  apply a.error_tendsto h alg hw (fun i => a.diff
    (constant_stream h alg hw (a.2.1 i)) h alg hw)
  intro i j
  rw [readAt_diff,readAt_constant]
  exact fun _ e => mem_symm.mpr (Or.inr (ZFSet.mem_sdiff.mp e))

theorem constant_diff :
    Tendsto (fun i => volume w (Mass.diff (constant (readAt s i)) s)) atTop (𝓝 0) := by
  apply a.error_tendsto h alg hw (fun i =>
    (constant_stream h alg hw (a.2.1 i)).diff a h alg hw)
  intro i j
  rw [readAt_diff,readAt_constant]
  exact fun _ e => mem_symm.mpr (Or.inl (ZFSet.mem_sdiff.mp e))

end Stream

end Idempotent_Ultrafilters.Universe.Mass
