module

public import Idempotent_Ultrafilters.KleeneClassicLower
public import Idempotent_Ultrafilters.TukeyBelow

/-!
# Compiling the stack evaluator into the finite schemes

The compiler is indexed by the number of arguments. A projection is
a genuine permutation followed by S3. At S9 it moves the old index to
the final position and discards it on the recursive call. The contents
of the dispatch column therefore depend on the arity, but not on the
input function or the type-two oracle.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Kleene.Classic

open Selective

variable {F G : (ℕ → ℕ) → ℕ} {a x : ℕ → ℕ} {c : Code} {v : List ℕ}
  {i r : ℕ} {u w : Ultrafilter ℕ}

def projection (k i : ℕ) := i :: (List.range k).erase i

private theorem arguments (l is : List ℕ) (ok : ∀ j ∈ is, j < l.length) :
    ∃ v, List.Forall₂ (fun j b => l[j]? = some b) is v := by
  induction is with
  | nil => exact ⟨[],.nil⟩
  | cons j js ih =>
    obtain ⟨v,h⟩ := ih (fun i m => ok i (.tail _ m))
    have hj := ok j (.head _)
    exact ⟨l[j] :: v,.cons (List.getElem?_eq_getElem hj) h⟩

theorem run_projection (ok : v[i]? = some r) :
    Run F a x initial (.perm (projection v.length i) .first) v r := by
  have m := List.mem_range.mpr (List.getElem?_eq_some_iff.mp ok).choose
  obtain ⟨w,p⟩ := arguments v ((List.range v.length).erase i)
    (fun _ h => List.mem_range.mp (List.mem_of_mem_erase h))
  exact .perm (List.perm_cons_erase m).symm (.cons ok p) .first

def twice : Scheme := .prec (.const 0) (.comp .succ .succ)

theorem run_twice (n : ℕ) (l : List ℕ) :
    Run F a x initial twice (n::l) (2*n) := by
  induction n with
  | zero => exact .zero .const
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega]
    exact .step ih (.comp .succ .succ)

/-- The first coordinate of the pair is a compile-time constant. -/
def address : ℕ → Scheme
  | 0 => .comp .succ twice
  | k+1 => .comp twice (address k)

theorem run_address (k n : ℕ) (l : List ℕ) :
    Run F a x initial (address k) (n::l) (productPair k n) := by
  induction k with
  | zero =>
    rw [show productPair 0 n = 2*n+1 by simp [productPair]]
    exact .comp (run_twice _ _) .succ
  | succ k ih =>
    rw [show productPair (k+1) n = 2 * productPair k n by
      simp only [productPair,pow_succ',mul_assoc]]
    exact .comp ih (run_twice _ _)

def lookup (k : ℕ) : Scheme := .comp (.swap .apply) (address k)

theorem run_lookup (k n : ℕ) (l : List ℕ) :
    Run F a x initial (lookup k) (n::l) (x (productPair k n)) :=
  .comp (run_address k n l) (.swap .apply)

/-- A permutation of the two indices followed by the argument list:
retain the new index first and put the old one last. -/
def order (k : ℕ) := 0 :: (past k ++ [1])

theorem order_perm (k : ℕ) : (order k).Perm (List.range (k+2)) := by
  rw [order,List.range_succ_eq_map,List.range_succ_eq_map,List.map_cons,List.map_map]
  exact (List.perm_append_singleton 1 (past k)).cons 0

theorem reorder (d e : ℕ) (v : List ℕ) :
    List.Forall₂ (fun i n => (d::e::v)[i]? = some n) (order v.length)
      (d :: (v ++ [e])) := by
  have t := past_correct d e v (le_refl v.length)
  rw [List.take_length] at t
  exact .cons rfl (List.rel_append t (.cons rfl .nil))

def lift : Code → ℕ → Scheme
  | .succ, _ => .succ
  | .const n, _ => .const n
  | .proj i, k => .perm (projection k i) .first
  | .comp g f, k => .comp (lift g (k+1)) (lift f k)
  | .prec f g, k => .prec (lift f (k-1)) (lift g (k+1))
  | .oracle i, _ => if i = 0 then .apply else lookup 0
  | .query p, k => .query (lift p (k+1))
  | .univ, k => .comp (.perm (order (k-1)) (.call (k-1) 2 true)) (lookup k)

def up (x : ℕ → ℕ) :=
  pack x fun k e => (lift (Code.ofIndex e) k).number

theorem up_input (x : ℕ → ℕ) (n : ℕ) :
    up x (productPair 0 n) = x n := pack_eq _ _ _ _

theorem up_index (x : ℕ → ℕ) (k e : ℕ) :
    up x (productPair (k+1) e) = (lift (Code.ofIndex e) k).number :=
  pack_eq _ _ _ _

theorem run_dispatch (e : ℕ) (v : List ℕ)
    (h : Run F a (up x) initial (lift (Code.ofIndex e) v.length) v r) :
    Run F a (up x) initial (lift .univ (e::v).length) (e::v) r := by
  let d := (lift (Code.ofIndex e) v.length).number
  have t := run_lookup (F := F) (a := a) (x := up x) (v.length+1) e v
  rw [up_index] at t
  refine Run.comp t (.perm (order_perm v.length) (reorder d e v) ?_)
  refine Run.call (by simp) (by decide) id ?_
  change Run F a (up x) initial (Scheme.ofIndex d) ((v ++ [e]).take v.length) r
  rw [show Scheme.ofIndex d = _ from Scheme.ofIndex_number _,List.take_left]
  exact h

/-- Each inductive evaluation, including a nested query whose subcalls
use different arities, is translated with the same packed real. -/
theorem lifting (h : Eval Code.ofIndex F (args a x) c v r) :
    Run F a (up x) initial (lift c v.length) v r := by
  induction h with
  | succ => exact .succ
  | const => exact .const
  | proj _ _ _ e => exact run_projection e
  | comp _ _ _ _ _ _ _ i j => exact .comp i j
  | zero _ _ _ _ _ i => exact .zero i
  | step _ _ _ _ _ _ _ _ i j => exact .step i j
  | oracle i n l =>
    cases i with
    | zero => exact .apply
    | succ i =>
      have t := run_lookup (F := F) (a := a) (x := up x) 0 n l
      rw [up_input] at t
      exact t
  | query _ _ _ _ i => exact .query i
  | univ e l _ _ i => exact run_dispatch e l i

theorem StackComputes.classic (h : StackComputes F G) : Computes F G := by
  obtain ⟨e,x,h⟩ := h
  refine ⟨(lift (Code.ofIndex e) 0).number,up x,fun a => ?_⟩
  rw [Scheme.ofIndex_number]
  exact lifting (h a)

/-- Two fixed numberings, with S6 and S9 simulated at every depth.
No selectivity, freeness or totality of the universal evaluator is used. -/
theorem computes_iff_stack : Computes F G ↔ StackComputes F G :=
  ⟨Computes.stack,StackComputes.classic⟩

theorem reducible_iff_indexed : Reducible w u ↔ IndexedReducible w u :=
  computes_iff_stack

theorem reducible_iff_generated (hu : IsSelective u) (hw : Free w) :
    Reducible w u ↔ Generated u w :=
  reducible_iff_indexed.trans (indexed_iff_generated hu hw)

theorem Reducible.analytic_definition (hu : PPoint u) (h : Reducible w u) :
    ∃ Γ : Bits → Bits → Prop, Analytic Γ ∧
      ∀ a, supp a ∈ w ↔ ∃ y, supp y ∈ u ∧ Γ a y :=
  (indexed_iff_reducible.mp (reducible_iff_indexed.mp h)).analytic_definition hu

theorem Reducible.not_idempotent (h : Reducible w u) (hu : IsSelective u) (hw : Free w) :
    ¬ Idempotent w :=
  (reducible_iff_indexed.mp h).not_idempotent hu hw

/-- The five descriptions with the permutation-and-deletion presentation
of the computation schemes. -/
theorem classification (hu : IsSelective u) (hw : Free w) :
    (Reducible w u ↔ Generated u w) ∧
    (Reducible w u ↔ Closure u w) ∧
    (Reducible w u ↔ TukeyBelow w u) ∧
    (Reducible w u ↔ GamifiedKatetov w u) ∧
    (Reducible w u → ¬ Idempotent w) :=
  let g := reducible_iff_generated hu hw
  ⟨g,reducible_iff_indexed.trans (indexed_iff_closure hu hw),
    g.trans (tukeyBelow_iff hu).symm,g.trans gamifiedKatetov_iff.symm,
    fun h => h.not_idempotent hu hw⟩

end Idempotent_Ultrafilters.Kleene.Classic
