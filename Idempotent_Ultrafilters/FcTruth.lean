module

public import Idempotent_Ultrafilters.FcArithmetic
public import Idempotent_Ultrafilters.JumpPrefix
public import Idempotent_Ultrafilters.InternalModels

/-!
# Failure of ranked truth in the recursive structure

A rank-indexed truth table stores successively better approximations
to prefix evaluation. Its two numerical clauses are a finite formula,
not a countable scheme. On standard-number domains admitting primitive
recursive reindexing, existence of these tables for all parameters is
equivalent to existence of ordinary prefix satisfaction tables.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Internal Internal.Jump Internal.Jump.Prefix
open Internal.Truth (Rel Primitive)
open Term

def Ranked (B : Rel) (Y : ℕ → Rel) : Prop :=
  (∀ z, Y 0 z ↔ B (arg z)) ∧ ∀ r z, Y (r+1) z ↔ step.eval (Y r) z

def RankedTruth (D : Domain) : Prop :=
  ∀ B : Rel, Coded D B → ∃ Y : ℕ → Rel,
    Coded D (fun a : ℕ × ℕ => Y a.1 a.2) ∧ Ranked B Y

theorem ranked_iff {D : Domain} (H : Primitive D) :
    RankedTruth D ↔ Truth.TruthSets D := by
  constructor
  · intro h B hb
    obtain ⟨Y,cY,h₀,hs⟩ := h B hb
    have g : Primrec (fun a : Truth.Program × ℕ => (a.1.length,addr a.1 a.2)) :=
      (Primrec.list_length.comp Primrec.fst).pair (addr_pr.comp Primrec.fst Primrec.snd)
    refine ⟨_, H.map cY g, Truth.sat_of_sound ?_⟩
    intro p n
    simpa only [List.append_nil] using step_eval h₀ hs p [] n p.code.length le_rfl
  · intro h B hb
    exact ((omega_of_prefix H h _ (H.map hb arg_pr)).truth H).iterate H step

variable {Γ : Ctx}

def pair (n m : Term Γ N) := test₂ Nat.pair Primrec₂.natPair n m
def lookup (t : Term Γ R) (r z : Term Γ N) := isZero (t.atNum (pair r z))

/-- Interpret an arithmetic formula with the previous row as its oracle. -/
def row : Jump.Formula → {Γ : Ctx} → Term Γ R → Term Γ N → Term Γ N → Form Γ
  | .zero, _, _, _, z => isZero z
  | .read, _, t, r, z => lookup t r z
  | .neg p, _, t, r, z => (row p t r z).neg
  | .both p q, _, t, r, z => .and (row p t r z) (row q t r z)
  | .ex p, _, t, r, z => .ex N (row p t.wk r.wk (pair z.wk (.var .here)))
  | .pre f hf p, _, t, r, z => row p t r ((un f hf).atNum z)

def decode (c : Val R) (r : ℕ) : Rel := fun z => c.val (Nat.pair r z) = 0

theorem row_eval (p : Jump.Formula) (t : Term Γ R) (r z : Term Γ N) (e : Env Γ) :
    (row p t r z).holds e ↔ p.eval (decode (t.eval e) (r.eval e)) (z.eval e) := by
  induction p generalizing Γ with
  | zero | read => rfl
  | neg p ih => exact not_congr (ih _ _ _ _)
  | both p q ih jh => exact and_congr (ih _ _ _ _) (jh _ _ _ _)
  | pre f hf p ih => exact ih t r ((un f hf).atNum z) e
  | ex p ih =>
    refine exists_congr fun i : Val N => ?_
    refine (ih t.wk r.wk (pair z.wk (.var .here)) (push i e)).trans ?_
    exact Iff.of_eq (congr
      (congrArg p.eval (congr (congrArg decode (t.eval_wk i e)) (r.eval_wk i e)))
      (congrArg (fun k => Nat.pair k i) (z.eval_wk i e)))

/-- T(0,z) reads the base parameter. T(r+1,z) applies one step to T(r,-). -/
def ranked (b t : Term Γ R) : Form Γ :=
  let z : Term (N::Γ) N := .var .here
  let r : Term (N::N::Γ) N := .var (.there .here)
  let w : Term (N::N::Γ) N := .var .here
  .and (.all N ((lookup t.wk (.num 0) z).iff (isZero (b.wk.atNum ((un arg arg_pr).atNum z)))))
    (.all N (.all N ((lookup t.wk.wk r.succ w).iff (row step t.wk.wk r w))))

theorem ranked_eval (b t : Term Γ R) (e : Env Γ) :
    (ranked b t).holds e ↔ Ranked (fun n => (b.eval e).val n = 0) (decode (t.eval e)) := by
  refine and_congr (forall_congr' fun z : Val N => ?_)
    (forall_congr' fun r : Val N => forall_congr' fun z : Val N => ?_)
  · rw [Form.holds_iff]
    change (decode (t.wk.eval (push z e)) 0 z ↔
      (b.wk.eval (push z e)).val (arg z) = 0) ↔ _
    rw [t.eval_wk,b.eval_wk]
  · rw [Form.holds_iff,row_eval]
    have ht := (t.wk.eval_wk z (push r e)).trans (t.eval_wk r e)
    change (decode (t.wk.wk.eval (push z (push r e))) (Nat.succ r) z ↔
      step.eval (decode (t.wk.wk.eval (push z (push r e))) r) z) ↔ _
    rw [ht]

def truth : Form [] :=
  .all R (.ex R (ranked (.var (.there .here)) (.var .here)))

theorem truth_iff : truth.holds emptyEnv ↔ Truth.TruthSets recursiveReals := by
  rw [← ranked_iff Truth.recursive_primitive]
  constructor
  · intro h B hb
    obtain ⟨b,hb⟩ := hb
    obtain ⟨t,ht⟩ := h b
    refine ⟨decode t,⟨t,fun _ => Iff.rfl⟩,?_⟩
    have he : B = (fun n => b.val n = 0) := by
      funext n
      exact propext (hb n).symm
    rw [he]
    exact (ranked_eval (Γ := [R,R]) (.var (.there .here)) (.var .here)
      (push t (push (t := R) b emptyEnv))).mp ht
  · intro h b
    obtain ⟨Y,⟨t,ht⟩,hy⟩ := h (fun n => b.val n = 0) ⟨b,fun _ => Iff.rfl⟩
    refine ⟨t,(ranked_eval _ _ _).mpr ?_⟩
    have he : Y = decode t := by
      funext r z
      exact propext (ht (r,z)).symm
    rw [he] at hy
    exact hy

def consequence (p : Form []) : Form [] :=
  .all F (.imp (free (.var .here)) p.wk)

/-- Refutation applies equally to every sentence implying ranked truth. -/
theorem no_consequence {p : Form []} (h : Derives [] (.imp p truth)) :
    ¬ Derives [] (consequence p) := by
  intro d
  have hf := (free_iff (.var .here) (push (t := F) recursiveUF emptyEnv)).mpr recursiveUF_free
  have hp := (p.holds_wk (u := F) recursiveUF emptyEnv).mp (sound d recursiveUF hf)
  exact Truth.recursive_not_truth (truth_iff.mp (sound h hp))

theorem no_truth : ¬ Derives [] (consequence truth) :=
  no_consequence (.intro (.hyp (List.mem_cons_self ..)))

end Idempotent_Ultrafilters.Higher.Fc
