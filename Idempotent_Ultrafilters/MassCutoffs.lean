module

public import Idempotent_Ultrafilters.MassInitialCover
public import Idempotent_Ultrafilters.MassWindowCode
public import Idempotent_Ultrafilters.RawAlignment

/-! # Finite cutoffs for countably many predense lists in an outer model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M W : Set V} (d : Space M)

private def precision (n : ℕ) := (n + 1) * (n + 2)

private theorem margin (n : ℕ) :
    1 - frac (precision n) (precision n) ≤ frac 1 n - frac 1 (n+1) := by
  rw [frac_diag,sub_sub_cancel]
  have e : frac 1 n - frac 1 (n+1) = 1 / (((n : ℝ)+1) * (n+2)) := by
    unfold frac
    push_cast
    field_simp
    ring
  rw [e]
  unfold precision
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Each list belongs to the ground model, but the sequence indexing
the lists can live in a larger model. A single lower-cut table suffices
for the latter model to find a summable error budget. -/
theorem cutoffs (hc : DependentChoice M) (hw : TransitiveZF W) (sub : M ⊆ W)
    {U : V} (mu : U ∈ M) {s : ℕ → V} (ms : omegaGraph s ∈ W) (su : ∀ i, s i ∈ U)
    (p : ℕ → ℕ → d.P) (ep : ∀ i j, d.site.code (p i j) = readAt (s i) j)
    (cover : ∀ i q, ∃ j, Site.Together q (p i j)) (r : ℕ) :
    ∃ k : ℕ → ℕ, MapCode W k ∧ ∀ i,
      1 - volume d.w (initial d.X (s i) (k i)) ≤ frac 1 (r+i) - frac 1 (r+(i+1)) := by
  let h := d.model
  let value (x : V) := mass d.C d.w (initial d.X (leftPart x) (num (rightPart x)))
  have iv : Internal M value :=
    fun tx => mass_internal h d.alg d.charge
      (initial_term h (Term.param d.alg.space) (tx.leftPart h) ((tx.rightPart h).num h))
  obtain ⟨A,ma,ea⟩ := Fusion.bound h mu h.infinity
  obtain ⟨L,ml,el⟩ := iv.code h ma
  let P (i n : ℕ) := frac (precision (r+i)) (precision (r+i)) <
    volume d.w (initial d.X (s i) n)
  have ex (i : ℕ) : ∃ n, P i n := by
    have lt : frac (precision (r+i)) (precision (r+i)) < 1 := by
      rw [frac_diag]
      exact sub_lt_self _ (by positivity)
    exact ((d.tendsto_initial hc (h.transitive mu (su i)) (p i) (ep i) (cover i)).eventually
      (lt_mem_nhds lt)).exists
  have ok (i j) : d.Event (readAt (s i) j) := by
    rw [← ep]
    exact ⟨(d.unpack (p i j)).mem,(d.unpack (p i j)).stream⟩
  have test : Diagonal.BinaryTest W P := by
    intro k a b ta tb
    have m := plus hw (f := fun _ => r) (Term.param (nat_mem_model hw r)) ta
    have z := times hw (Number.succ m hw) (Number.succ (Number.succ m hw) hw)
    have f := ((Diagonal.term hw ms ta).pair tb hw).pair (z.pair z hw) hw
    apply (f.mem (Term.param (sub ml))).congr
    intro v _
    have t := el _ (ea _ (su (a v)) _ (nat_mem_omega (b v))) (precision (r+a v))
      (precision (r+a v))
    simpa only [P,value,precision,leftPart_pair,rightPart_pair,num_nat,
      (d.initial_event (ok (a v)) (b v)).2.mass_eq] using t
  refine ⟨Diagonal.pick ex,omegaGraph_of_term hw
    (Diagonal.least hw test ex ((first W 0).num hw)),fun i => ?_⟩
  have q : frac (precision (r+i)) (precision (r+i)) <
      volume d.w (initial d.X (s i) (Diagonal.pick ex i)) := Diagonal.pick_spec ex i
  exact (sub_le_sub_left q.le 1).trans (margin (r+i))

end Idempotent_Ultrafilters.Universe.Mass.Space
