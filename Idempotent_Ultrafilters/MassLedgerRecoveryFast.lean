module

public import Idempotent_Ultrafilters.MassLedgerSpace
public import Idempotent_Ultrafilters.MassLedgerTail

/-! # Uniform approximation by finite-coordinate events inside the ground model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model

open ForcingName Filter
open scoped Topology

variable {N : Set V} (d : Model N) {s A : V}

noncomputable def approxError (s A : V) :=
  join (diff (constant A) s) (diff s (constant A))

private theorem error_term {k} {s a : Env k → V} (h : TransitiveZF N)
    (hs : Term N s) (ha : Term N a) : Term N fun u => approxError (s u) (a u) :=
  join_term h (diff_term h (constant_term h ha) hs) (diff_term h hs (constant_term h ha))

private theorem error_event (e : d.stage.Event s) (a : A ∈ d.stage.C) :
    d.stage.Event (approxError s A) :=
  ((d.stage.constant_event a).diff e).join (e.diff (d.stage.constant_event a))

def approxScale (n : ℕ) := (n + 1) * (n + 2)

private theorem budget (n : ℕ) : frac 1 (approxScale n) ≤ frac 1 n - frac 1 (n+1) := by
  have e : frac 1 n - frac 1 (n+1) = 1 / (((n : ℝ)+1) * (n+2)) := by
    unfold frac
    push_cast
    field_simp
    ring
  rw [e]
  unfold frac approxScale
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

noncomputable def approxPool (s : V) (n : ℕ) :=
  ZFSet.sep (fun A => mass d.stage.C d.stage.w (approxError s A) < frac 1 (approxScale n))
    d.stage.C

private theorem pool_term {k} {s : Env k → V} {n : Env k → ℕ}
    (hs : Term N s) (hn : Number N n) : Term N fun u => d.approxPool (s u) (n u) := by
  apply (Term.param d.stage.alg.family).comprehend d.model
  have n1 := Number.succ hn.lift d.model
  have n2 := Number.succ n1 d.model
  have one : Number N (fun _ : Env (k+1) => 1) := Term.param (nat_mem_model d.model 1)
  exact (mass_internal d.model d.stage.alg d.charge
    (error_term d.model hs.weaken (first N k))).lt
      (Cut.fraction d.model one (times d.model n1 n2)) d.model

/-- A single definable operation on all streams. The choices only use
internal mass comparisons, and never depend on a particular generic. -/
noncomputable def approx (s : V) (n : ℕ) :=
  d.chooseIn d.stage.alg.family (d.approxPool s n)

theorem approx_term {k} {s : Env k → V} {n : Env k → ℕ}
    (hs : Term N s) (hn : Number N n) : Term N fun u => d.approx (s u) (n u) :=
  d.chooseIn_term d.stage.alg.family (d.pool_term hs hn)

private theorem approx_spec (e : d.stage.Event s) (n : ℕ) :
    d.approx s n ∈ d.stage.C ∧
    volume d.w (approxError s (d.approx s n)) ≤ frac 1 n - frac 1 (n+1) := by
  have m : d.approxPool s n ∈ N :=
    (d.pool_term (Term.param e.1) (n := fun _ => n)
      (Term.param (nat_mem_model d.model n))).closed Fin.elim0 (fun i => Fin.elim0 i)
  have lim : Tendsto (fun i => volume d.w (approxError s (readAt s i))) atTop (𝓝 0) := by
    apply e.2.error_tendsto d.model d.stage.alg d.charge
      (fun i => (d.error_event e (e.2.2.1 i)).2)
    intro i j x hx
    simp only [approxError,readAt_join,readAt_diff,readAt_constant,ZFSet.mem_union,
      ZFSet.mem_sdiff] at hx
    exact mem_symm.mpr hx
  have pos : 0 < frac 1 (approxScale n) := by unfold frac; positivity
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds pos)).exists
  have em : readAt s i ∈ d.approxPool s n := ZFSet.mem_sep.mpr ⟨e.2.2.1 i,by
    rw [(d.error_event e (e.2.2.1 i)).2.mass_eq]
    exact hi⟩
  have sel : d.approx s n ∈ d.approxPool s n := d.chooseIn_mem d.stage.alg.family m
    (fun _ a => (ZFSet.mem_sep.mp a).1) ⟨_,em⟩
  obtain ⟨a,b⟩ := ZFSet.mem_sep.mp sel
  rw [(d.error_event e a).2.mass_eq] at b
  exact ⟨a,b.le.trans (budget n)⟩

theorem approx_mem (e : d.stage.Event s) (n : ℕ) : d.approx s n ∈ d.stage.C :=
  (d.approx_spec e n).1

theorem hit_approx {G : Set d.stage.P} (hg : d.stage.site.GroundGeneric G)
    (e : d.stage.Event s) :
    d.stage.Hit G s ↔ ∀ᶠ n in atTop, d.stage.Hit G (constant (d.approx s n)) := by
  have seq : omegaGraph (fun n => approxError s (d.approx s n)) ∈ N :=
    omegaGraph_of_term d.model (error_term d.model (Term.param e.1)
      (d.approx_term (Term.param e.1) ((first N 0).num d.model)))
  have tail := d.stage.avoid_tail (d.choice.dependentChoice d.model) seq
    (fun n => d.error_event e (d.approx_mem e n)) (fun n => (d.approx_spec e n).2) hg
  have eq : ∀ᶠ n in atTop, d.stage.Hit G s ↔ d.stage.Hit G (constant (d.approx s n)) := by
    filter_upwards [tail] with n hn
    have c := d.stage.constant_event (d.approx_mem e n)
    rw [approxError,d.stage.hit_join hg (c.diff e) (e.diff c),d.stage.hit_diff hg c e,
      d.stage.hit_diff hg e c] at hn
    tauto
  exact ⟨fun a => eq.mono fun _ b => b.mp a,
    fun a => (eq.and a).exists.elim fun _ b => b.1.mpr b.2⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Model
