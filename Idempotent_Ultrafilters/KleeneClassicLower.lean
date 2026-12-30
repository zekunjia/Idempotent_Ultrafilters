module

public import Idempotent_Ultrafilters.KleeneClassic

/-!
# Simulating the permutation schemes by stack programs

The compiler tracks which functions remain in scope, not merely which
of them is first. At S9 the remaining context is part of the address
used to read the translated index from the parameter. The index passed
to the universal program is always decoded by the same decoder.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Kleene.Classic

open Encodable

variable {F G : (ℕ → ℕ) → ℕ} {a x : ℕ → ℕ}
  {s : Slots} {c : Scheme} {v : List ℕ} {r : ℕ}

/-- Skip the two numbers used for the new and old program indices. -/
def past (k : ℕ) := (List.range k).map fun i => i+2

theorem past_correct (d e : ℕ) (l : List ℕ) {k : ℕ} (h : k ≤ l.length) :
    List.Forall₂ (fun i n => (d::e::l)[i]? = some n) (past k) (l.take k) := by
  apply List.forall₂_of_length_eq_of_get
  · simp [past,Nat.min_eq_left h]
  intro i hi hi'
  simp only [List.get_eq_getElem,past,List.getElem_map,List.getElem_range,
    List.getElem_take,List.getElem?_cons_succ]
  exact List.getElem?_eq_getElem _

def fetch (k : ℕ) : Code := .comp (.oracle 1) (.comp (pair 0) (.const k))

theorem eval_fetch (k n : ℕ) (l : List ℕ) :
    Eval Code.ofIndex F (args a x) (fetch k) (n :: l) (x (productPair k n)) :=
  .comp _ _ _ (productPair k n) _ (.comp _ _ _ k _ (.const _ _) (eval_pair rfl k))
    (.oracle 1 _ _)

def exchange : List Bool → List Bool
  | i::j::bs => j::i::bs
  | bs => bs

def lower : Scheme → Slots → Code
  | .succ, _ => .succ
  | .const n, _ => .const n
  | .first, _ => .proj 0
  | .comp g f, t => .comp (lower g t) (lower f t)
  | .prec f g, t => .prec (lower f t) (lower g t)
  | .perm is p, t => .route is (lower p t)
  | .swap p, t => lower p (exchange t.1,t.2)
  | .apply, t => if t.1.headD false then fetch 0 else .oracle 0
  | .query p, t => .query (lower p t)
  | .call k m b, t =>
    .comp (.route (0::past k) .univ) (fetch (encode (t.1.take m,b)+1))

def dispatch (i e : ℕ) : ℕ :=
  (lower (Scheme.ofIndex e) ((decode (α := Slots) i).getD initial)).number

def down (x : ℕ → ℕ) := pack x dispatch

theorem down_input (x : ℕ → ℕ) (n : ℕ) :
    down x (productPair 0 n) = x n :=
  pack_eq _ _ _ _

theorem down_index (x : ℕ → ℕ) (s : Slots) (e : ℕ) :
    down x (productPair (encode s + 1) e) = (lower (Scheme.ofIndex e) s).number := by
  rw [down,pack_eq]
  simp [dispatch]

/-- Preservation includes partial programs at arbitrary subcalls.
At a permutation the old stack may stay below the newly selected
arguments: defined computations are insensitive to its presence. -/
theorem Run.lowering (h : Run F a x s c v r) :
    Eval Code.ofIndex F (args a (down x)) (lower c s) v r := by
  induction h with
  | succ => exact .succ _ _
  | const => exact .const _ _
  | first => exact .proj 0 _ _ rfl
  | comp _ _ i j => exact .comp _ _ _ _ _ i j
  | zero _ i => exact .zero _ _ _ _ i
  | step _ _ i j => exact .step _ _ _ _ _ _ i j
  | perm _ pos _ i => exact i.select pos
  | swap _ i => exact i
  | @apply b l z n v =>
    cases b with
    | false => exact .oracle 0 _ _
    | true =>
      have t := eval_fetch (F := F) (a := a) (x := down x) 0 n v
      rw [down_input] at t
      exact t
  | query _ i => exact .query _ _ _ i
  | @call l z e v r k m b hk _ _ _ i =>
    let d := (lower (Scheme.ofIndex e) (l.take m,b)).number
    refine Eval.comp _ _ _ d _ ?_ ?_
    · have t := eval_fetch (F := F) (a := a) (x := down x) (encode (l.take m,b)+1) e v
      rw [down_index] at t
      exact t
    · have t : Eval Code.ofIndex F (args a (down x)) .univ (d :: v.take k) r :=
        .univ _ _ _ (by rw [show Code.ofIndex d = _ from Code.ofIndex_number _]; exact i)
      exact t.select (.cons rfl (past_correct d e v hk))

theorem Run.unique {r' : ℕ} (h : Run F a x s c v r) (k : Run F a x s c v r') : r = r' :=
  h.lowering.unique k.lowering

/-- Stack evaluation with the built-in decoder, for arbitrary type-two
input and output functionals. -/
def StackComputes (F G : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ (e : ℕ) (x : ℕ → ℕ), ∀ a, Eval Code.ofIndex F (args a x) (Code.ofIndex e) [] (G a)

theorem Computes.stack (h : Computes F G) : StackComputes F G := by
  obtain ⟨e,x,h⟩ := h
  refine ⟨(lower (Scheme.ofIndex e) initial).number,down x,fun a => ?_⟩
  rw [Code.ofIndex_number]
  exact (h a).lowering

end Idempotent_Ultrafilters.Kleene.Classic
