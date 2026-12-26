module

public import Idempotent_Ultrafilters.RelAnalyticRepresent
public import Idempotent_Ultrafilters.RelProfileClosed

/-!
# Trees of paired binary prefixes

These use the common three-track node format with the numerical track
fixed to the identity. The two remaining tracks record masks and packed
agreements. No downward-closure assumption on the supplied set is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName

variable {M : Set V} {A R B S : Set ℕ} {T : V}

noncomputable def coreNode (A R : Set ℕ) (n : ℕ) : V := Analytic.node A R id n

def Branch (T : V) (A R : Set ℕ) := ∀ n, coreNode A R n ∈ T

theorem coreNode_eq {n : ℕ} :
    coreNode B S n = coreNode A R n ↔
      ∀ i < n, (i ∈ B ↔ i ∈ A) ∧ (i ∈ S ↔ i ∈ R) := by
  constructor
  · intro e i hi
    have a := Analytic.node_agree (show Analytic.node B S id n = Analytic.node A R id n from e) i hi
    exact ⟨a.1,a.2.1⟩
  · intro e
    exact Analytic.node_congr fun i hi => ⟨(e i hi).1,(e i hi).2,rfl⟩

theorem coreNode_term (h : TransitiveZF M) {l : ℕ} {a r : Env l → Set ℕ} {n : Env l → ℕ}
    (ha : RealTerm M a) (hr : RealTerm M r) (hn : Number M n) :
    Term M fun v => coreNode (a v) (r v) (n v) := by
  have mid : Unary M id := fun i => i
  have g : RealTerm M (fun _ : Env l => codeGraph id) :=
    Term.param (numeric_real h (mid.graph_mem h))
  simpa only [Recovery.leftInverse,coreNode] using Analytic.node_term h ha hr g hn

theorem branch_def (h : TransitiveZF M) (wt : T ∈ M) : Pure.StemTest M (Branch T) := by
  intro l a r ha hr
  unfold Branch
  apply allNat h
  exact (coreNode_term h ha.weaken hr.weaken ((first M l).num h)).mem (Term.param wt)

end Idempotent_Ultrafilters.Universe.Rel.Profile
