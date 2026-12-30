module

public import Idempotent_Ultrafilters.FefermanLabelBands
public import Idempotent_Ultrafilters.PrimaryZFPairing
public import Idempotent_Ultrafilters.UniverseReadAt

/-! # Recognizing a permitted finite condition in a transitive model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {c : V} {l : ℕ} {n : Env l → ℕ} {p : Env l → V}

theorem allowed_def (h : TransitiveZF M) (mc : c ∈ M) (k : ℕ)
    (hn : Number M n) (hp : Term M p) :
    Definable M (fun v => Allowed c k (n v) (p v)) := by
  unfold Allowed
  apply Tower.ball h hp
  apply (row_def h mc (first M l)).or
  apply exNat h
  have j := (first M (l+1)).num h
  have idx : Number M fun v : Env (l+2) => (num (v 0)).unpair.1 := by
    have r := (Term.param (BinarySplit.standard_pairing h)).readAt j h
    have e : ∀ i, Nat.pairEquiv.symm i = i.unpair := fun _ => rfl
    simpa only [e,readAt_graph,BinarySplit.entry,leftPart_pair,num_nat] using (r.leftPart h).num h
  have t := (Term.param (nat_mem_model h k)).unordered (Term.param h.infinity) h
    (n := l+2)
  have u := t.pair j h
  have z := (first M l).weaken
  have a := (u.pair (Term.param (nat_mem_model h k)) h).eq z
  have b := (u.pair (Term.param h.infinity) h).eq z
  apply ((a.or b).and (idx.mem hn.lift.lift)).congr
  intro v _
  simp only [Bool.exists_bool,bit,Bool.false_eq_true,ite_false,ite_true,nat_mem]
  tauto

end Idempotent_Ultrafilters.Universe.Feferman
