module

public import Idempotent_Ultrafilters.FcBridgeTag
public import Idempotent_Ultrafilters.ProgramMachines
public import Idempotent_Ultrafilters.FcProof
public import Idempotent_Ultrafilters.LambdaCoreFree
public import Idempotent_Ultrafilters.LambdaCoreBooleans

/-!
# Closed implementations of the numerical symbols

A primitive takes the first entry of its input vector first. Unary and binary symbols are
realized by the fixed vocabulary, and tagged symbols by their actual programs. Three functions
used by the elementary equations have specified implementations so that
their laws are derivable by computation, even on variable arguments.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.IntoLambda

open Degree
open scoped Lambda

noncomputable section

open PRCode.Vocabulary (machines)

def flipFn : Lambda.Term [] Lambda.R := .lam (Lambda.CoreSearch.flip (.var .zero))

open Classical in
def unary (f : ℕ → ℕ) (h : Primrec f) : Lambda.Term [] Lambda.R :=
  if f = Nat.succ then .suc else
  if f = (fun i : ℕ => 1 - i) then flipFn else compiled (machines.oneCode h)

open Classical in
def binary (f : ℕ × ℕ → ℕ) (h : Primrec f) : Lambda.Term [] (Lambda.N ⇒ₜ Lambda.R) :=
  if f = gateValue then Lambda.Search.signal else compiled (machines.twoCode (f := Function.curry f) h)

open Classical in
def many {k : ℕ} (f : Args (k+2) → ℕ) (h : Primrec f) : Lambda.Term [] (numeric (k+3)) :=
  if a : ∃ p : PRCode k, Programs.symbol p = f then compiled (tagged a.choose)
  else (program (k+2) f h).choose

def symbol : (k : ℕ) → (f : Args k → ℕ) → Primrec f →
    Lambda.Term [] (numeric (k+1))
  | 0, f, h => unary f h
  | 1, f, h => binary f h
  | _+2, f, h => many f h

theorem symbol_tag {n : ℕ} (p : PRCode n) :
    symbol (n+2) (Programs.symbol p) (Programs.primitive p) = compiled (tagged p) := by
  have a : ∃ q : PRCode n, Programs.symbol q = Programs.symbol p := ⟨p,rfl⟩
  rw [symbol,many,dite_eq_left a,Programs.distinct n a.choose_spec]

theorem symbol_succ :
    symbol 0 Nat.succ Primrec.succ = Lambda.Term.suc := by
  change unary Nat.succ Primrec.succ = _
  rw [unary,ite_eq_left rfl]

theorem symbol_bit :
    symbol 0 (fun i : ℕ => 1 - i) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) =
      flipFn := by
  have a : (fun i : ℕ => 1 - i) ≠ Nat.succ := fun e => by
    have h := congrFun e 1
    contradiction
  change unary (fun i => 1-i) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) = _
  erw [unary,ite_eq_right a,ite_eq_left rfl]

theorem symbol_gate : symbol 1 gateValue gate_primitive = Lambda.Search.signal := by
  change binary gateValue gate_primitive = _
  erw [binary,ite_eq_left rfl]

theorem symbol_spec (k : ℕ) (f : Args k → ℕ) (h : Primrec f) :
    (symbol k f h).Unindexed ∧ ∀ v, feed (k+1) (symbol k f h) v = f (tuple k v) := by
  match k with
  | 0 =>
    change ℕ → ℕ at f
    change (unary f h).Unindexed ∧ ∀ v, feed 1 (unary f h) v = f v.head
    by_cases e : f = Nat.succ
    · subst f
      erw [unary,ite_eq_left rfl]
      exact ⟨trivial,fun _ => rfl⟩
    by_cases g : f = (fun i : ℕ => 1 - i)
    · subst f
      erw [unary,ite_eq_right e,ite_eq_left rfl]
      exact ⟨⟨trivial,trivial,trivial⟩,fun v =>
        Lambda.CoreSearch.flip_interp (Γ := [Lambda.N]) (.var .zero) ((),v.head)⟩
    erw [unary,ite_eq_right e,ite_eq_right g]
    refine ⟨compiled_free _,fun v => ?_⟩
    rw [← List.Vector.ofFn_get v,compiled_feed,List.Vector.head_ofFn]
    exact Eq.trans (congrArg (PRCode.standard.run _) (by funext i; fin_cases i; rfl))
      (congrFun (machines.std_unary h) (v.get 0))
  | 1 =>
    change ℕ × ℕ → ℕ at f
    change (binary f h).Unindexed ∧ ∀ v, feed 2 (binary f h) v = f (v.head,v.tail.head)
    by_cases e : f = gateValue
    · subst f
      erw [binary,ite_eq_left rfl]
      refine ⟨?_,fun v => ?_⟩
      · simp only [Lambda.Search.signal,Lambda.Search.hold,Lambda.Term.K,
          Lambda.Term.Unindexed,true_and]
      change Nat.rec (motive := fun _ => ℕ) 0 (fun _ _ => v.tail.head) v.head =
        if v.head = 0 then 0 else v.tail.head
      cases v.head <;> simp
    erw [binary,ite_eq_right e]
    refine ⟨compiled_free _,fun v => ?_⟩
    rw [← List.Vector.ofFn_get v,compiled_feed,List.Vector.head_ofFn,List.Vector.tail_ofFn,
      List.Vector.head_ofFn]
    have eq := congrFun (congrFun (machines.std_binary (f := Function.curry f) h)
      (v.get 0)) (v.get 1)
    exact Eq.trans (congrArg (PRCode.standard.run _) (by
      funext i; fin_cases i <;> rfl)) eq
  | n+2 =>
    rw [symbol,many]
    split
    next a =>
      exact ⟨compiled_free _,fun v => (tagged_eval a.choose v).trans
        (congrFun a.choose_spec _)⟩
    next => exact (program _ f h).choose_spec

end

end Idempotent_Ultrafilters.Higher.Fc.IntoLambda
