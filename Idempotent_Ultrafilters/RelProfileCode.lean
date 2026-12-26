module

public import Idempotent_Ultrafilters.RelAnalyticTree
public import Idempotent_Ultrafilters.RelBox
public import Idempotent_Ultrafilters.RelProfilePack
public import Idempotent_Ultrafilters.RelProfileTail
public import Idempotent_Ultrafilters.RelWitness

/-! # Two closed sets of signed profiles and a common tail witness -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

namespace Profile

open scoped symmDiff

variable {K : Bool → V}

/-- Relative closure of a set of pairs of reals coded in the model.
Coordinates are the sampled mask and the packed test-agreement matrix. -/
def Closed (M : Set V) (K : Bool → V) (b : Bool) : Prop :=
  ∀ A ∈ reals M, ∀ R ∈ reals M,
    (∀ k : ℕ, ∃ B ∈ reals M, ∃ S ∈ reals M, RelWitness K b B S ∧
      ∀ i < k, (i ∈ B ↔ i ∈ A) ∧ (i ∈ S ↔ i ∈ R)) → RelWitness K b A R

/-- A negative and a positive profile whose masks differ on X. -/
def Join (K : Bool → V) : Analytic.Predicate := fun X Y z =>
  RelWitness K false (bits z 0) (bits z 2) ∧
  RelWitness K true (bits z 1) (bits z 3) ∧
  bits z 0 ∆ bits z 1 = X ∧ Covers (bits z 2) (bits z 3) Y (cutoff z)

theorem track_term (h : TransitiveZF M) {l : ℕ} {g : Env l → Set ℕ}
    (hg : RealTerm M g) (t : ℕ) : RealTerm M fun v => bits (Recovery.decode (g v)) t := by
  have a : Number M (fun _ : Env (l+1) => t) := Term.param (nat_mem_model h t)
  have b : Number M (fun _ : Env (l+1) => 1) := Term.param (nat_mem_model h 1)
  apply realAbstraction h (fun v i => Recovery.decode (g v) (Bases.cell t i) = 1)
  exact ((Recovery.decode_term h hg.weaken (numbered h a ((first M l).num h))).eq b).congr
    fun _ _ => nat_inj.eq_iff

theorem track_mem (h : TransitiveZF M) {z : ℕ → ℕ} (hz : MapCode M z) (t : ℕ) :
    bits z t ∈ reals M := by
  have g : RealTerm M (fun _ : Env 0 => codeGraph z) := Term.param (numeric_real h hz)
  have d := (track_term h g t).closed Fin.elim0 (fun i => Fin.elim0 i)
  rwa [Recovery.leftInverse] at d

theorem join_internal (h : TransitiveZF M) (wk : ∀ b, K b ∈ M) :
    Analytic.Internal M (Join K) := by
  apply Analytic.internal_of_decode h
  intro l x y g hx hy hg
  have t := track_term h hg
  have a : Number M (fun _ : Env (l+1) => 4) := Term.param (nat_mem_model h 4)
  have b := Recovery.decode_term h hg.weaken (numbered h a ((first M l).num h))
  refine (((t 0).pair (t 2) h).mem (Term.param (wk false))).and
    ((((t 1).pair (t 3) h).mem (Term.param (wk true))).and (Definable.and ?_ ?_))
  · exact ((symm_term h (t 0) (t 1)).eq hx).congr fun _ _ => real_inj.eq_iff
  · exact covers_def h (k := fun v => cutoff (Recovery.decode (g v))) (t 2) (t 3) hy b

theorem cutoff_mem (h : TransitiveZF M) {z : ℕ → ℕ} (hz : MapCode M z) :
    MapCode M (cutoff z) := by
  have e : Unary M (cutoff z) := fun i =>
    apply_number h (f := z) hz (numbered h (Term.param (nat_mem_model h 4)) i)
  exact e.graph_mem h

end Profile

end Idempotent_Ultrafilters.Universe.Rel
