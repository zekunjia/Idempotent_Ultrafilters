module

public import Idempotent_Ultrafilters.FcCoreSignal

/-! # Search by elementary equations in the combinator calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace SmallSearch

open Ty Term Search

variable {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

def remainder : Form Γ → Form Γ
  | .and _ (.and a (.and b (.and _ c))) => .and a (.and b c)
  | _ => .bot

def freeness (u : Var Γ F) := (requirements u).and (remainder (free (.var u)))

def statement : Form [] :=
  .all F (.imp (freeness .here) (.ex F (searches .here)))

theorem free_implies_search : BasicProof [] statement := by
  apply Proof.gen
  apply Proof.intro
  have d : BasicProof [freeness (Γ := [F]) .here] (requirements .here) := .left first
  exact .mp (.intro (search .here (List.mem_cons_self ..))) d

theorem offset (n m : ℕ) :
    Nat.rec (motive := fun _ => ℕ) (n + 1) (fun _ v => v + 1) m = n+1+m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem requirements_iff (u : Val F) :
    (requirements .here).holds (push (t := F) u emptyEnv) ↔
      (clauses .here).holds (push (t := F) u emptyEnv) := by
  rw [clauses_iff]
  refine and_congr (forall_congr' fun _ : Val R => Form.holds_or _ _ _) ?_
  constructor
  · intro g f hf n
    obtain ⟨m,w⟩ := g f hf n
    change ℕ at m
    exact ⟨n+1+m,by omega,(congrArg f.val (offset n m)).symm.trans w⟩
  · intro g f hf n
    obtain ⟨i,hi,w⟩ := g f hf n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact ⟨j,(congrArg f.val (offset n j)).trans w⟩

theorem freeness_iff (u : Val F) :
    (freeness .here).holds (push (t := F) u emptyEnv) ↔
      (free (.var .here)).holds (push (t := F) u emptyEnv) := by
  let e : Env [F] := push (t := F) u emptyEnv
  let a := remainder (free (Γ := [F]) (.var .here))
  apply (and_congr (requirements_iff u) (Iff.rfl (a := a.holds e))).trans
  exact ⟨fun ⟨⟨p,s⟩,q,r,t⟩ => ⟨p,q,r,s,t⟩,fun ⟨p,q,r,s,t⟩ => ⟨⟨p,s⟩,q,r,t⟩⟩

theorem meaning : statement.holds emptyEnv ↔ searchSentence.holds emptyEnv :=
  forall_congr' fun u : Val F => imp_congr (freeness_iff u) Iff.rfl

end SmallSearch

end Idempotent_Ultrafilters.Higher.Fc
