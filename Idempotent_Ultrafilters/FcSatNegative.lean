module

public import Idempotent_Ultrafilters.FcRecursiveFrame

/-!
# Failure of the compositional sentence in the recursive model

This obstruction uses just the numerical projection implied by the
six clauses. It does not require any equivalence with a ranked table.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open SatSyntax

private theorem eval_check {Γ : Ctx} (e : Env Γ) (T : Term Γ R) (p s : Term Γ N) :
    (check T p s).holds e ↔ recursiveFrame.satAt (T.eval e) (p.eval e) (s.eval e) :=
  Iff.rfl

private theorem eval_value {Γ : Ctx} (e : Env Γ) (s t : Term Γ N) :
    (value s t).eval e = recursiveFrame.tv (s.eval e) (t.eval e) := rfl

private theorem eval_write {Γ : Ctx} (e : Env Γ) (s i m : Term Γ N) :
    (write s i m).eval e = recursiveFrame.put (s.eval e) (i.eval e) (m.eval e) := rfl

private theorem eval_less {Γ : Ctx} (e : Env Γ) (s t : Term Γ N) :
    (less s t).holds e ↔ recursiveFrame.LT (s.eval e) (t.eval e) := Iff.rfl

private theorem eval_pair {Γ : Ctx} (e : Env Γ) (s t : Term Γ N) :
    (pair s t).eval e = recursiveFrame.pair (s.eval e) (t.eval e) := rfl

private theorem eval_atNum {Γ : Ctx} (e : Env Γ) (B : Term Γ R) (s : Term Γ N) :
    (B.atNum s).eval e = recursiveFrame.read (B.eval e) (s.eval e) := rfl

private theorem eval_predTag {Γ : Ctx} (e : Env Γ) (k : Term Γ N) :
    (predTag k).holds e ↔ k.eval e = recursiveFrame.numeral 2 ∨
        recursiveFrame.LE (recursiveFrame.numeral 6) (k.eval e) :=
  Form.holds_or _ _ _

theorem satisfies_iff {Γ : Ctx} (e : Env Γ) (B T : Term Γ R) :
    (satisfies B T).holds e ↔ recursiveFrame.Bits (T.eval e) ∧
      recursiveFrame.Clauses (fun n => recursiveFrame.read (B.eval e) n = recursiveFrame.zero)
        (T.eval e) := by
  erw [satisfies,Form.holds,Lambda.Henkin.Frame.clauses_iff]
  refine and_congr ?_ ?_
  · exact forall_congr' fun n : Val N => by
      change (Nat.sub ((T.wk.eval (push (t := N) n e)).val n) 1 = 0) ↔ _
      rw [Term.eval_wk]
      rfl
  · simp only [Form.holds,Form.holds_iff,Form.holds_neg,eval_check,eval_pair,eval_less,
      eval_value,eval_write,Term.eval_wk,eval_predTag,isZero,eval_atNum]
    rfl

theorem satisfaction_false : ¬ truthSets.holds emptyEnv := by
  intro h
  apply recursive_no_tables
  intro b
  obtain ⟨t,ht⟩ := h b
  exact ⟨t,(satisfies_iff (push (t := R) t (push (t := R) b emptyEnv))
    (.var (.there .here)) (.var .here)).mp ht⟩

theorem no_sufficient {full : Bool} {p : Form []} (d : Proof full [] (.imp p truthSets)) :
    ¬ Proof full [] (consequence p) := by
  intro g
  have hf := (free_iff (.var .here) (push (t := F) recursiveUF emptyEnv)).mpr recursiveUF_free
  have hp := (p.holds_wk (u := F) recursiveUF emptyEnv).mp (sound g.widen recursiveUF hf)
  exact satisfaction_false (sound d.widen hp)

theorem no_satisfaction (full : Bool) : ¬ Proof full [] (consequence truthSets) :=
  no_sufficient (.intro (.hyp (List.mem_cons_self ..)))

end Idempotent_Ultrafilters.Higher.Fc
