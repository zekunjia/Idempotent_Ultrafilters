module

public import Idempotent_Ultrafilters.InternalAbstraction

/-!
# Truth cannot be defined in its own language

A diagonal using the program as its own numerical assignment suffices;
no self-referential syntax constructor is needed. The concrete domain
below consists of functions whose graphs are definable with the indicated
base predicate. It illustrates the distinction between coding each
individual predicate and coding one satisfaction table for all of them.
-/

@[expose] public section

open Encodable Set Filter

namespace Idempotent_Ultrafilters.Higher.Internal.Truth

variable {B : Rel}

theorem undefinable {T : Table} (hT : Sat B T) (p : Expr) :
    ¬ ∀ z : Program × ℕ, T z ↔ p.eval B B (encode z) := by
  intro h
  let q := Expr.neg (Expr.atArg (.pair .arg .arg) p)
  let e := encode q.code
  have he := (hT.sound q e).symm.trans (h (q.code,e))
  change (¬ p.eval B B (Nat.pair e e)) ↔ p.eval B B (Nat.pair e e) at he
  exact iff_not_self he.symm

def DefGraph (B : Rel) (f : ℕ → ℕ) : Prop :=
  ∃ p : Expr, ∀ n m, p.eval B B (Nat.pair n m) ↔ f n = m

def Expr.either (p q : Expr) : Expr := (p.neg.conj q.neg).neg

theorem Expr.either_eval (p q : Expr) (n : ℕ) :
    (p.either q).eval B B n ↔ p.eval B B n ∨ q.eval B B n := by
  simp only [either, eval]
  tauto

theorem DefGraph.zeros {f : ℕ → ℕ} (h : DefGraph B f) :
    ∃ p : Expr, ∀ n, p.eval B B n ↔ f n = 0 := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.atArg (.pair .arg (.num 0)) p, fun n => hp n 0⟩

theorem DefGraph.binary {f : ℕ → ℕ} (p : Expr) (h : ∀ n, p.eval B B n ↔ f n = 0)
    (hb : ∀ n, f n ≤ 1) : DefGraph B f := by
  let a := Expr.atArg Term.arg.left p
  refine ⟨(a.conj (.eq Term.arg.right (.num 0))).either
    (a.neg.conj (.eq Term.arg.right (.num 1))), ?_⟩
  intro n m
  simp only [Expr.either_eval, a, Expr.eval, Term.val, Nat.unpair_pair, h]
  have := hb n
  omega

theorem DefGraph.cap {f g : ℕ → ℕ} (hf : DefGraph B f) (hg : DefGraph B g) :
    DefGraph B (fun n => max (f n) (g n)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  let n := Term.arg.left.left.left
  let y := Term.arg.left.left.right
  let a := Term.arg.left.right
  let b := Term.arg.right
  let e := ((Expr.lt a b).conj (.eq b y)).either ((Expr.lt a b).neg.conj (.eq a y))
  let φ := (Expr.atArg (.pair n a) p).conj ((Expr.atArg (.pair n b) q).conj e)
  refine ⟨φ.ex.ex, ?_⟩
  intro i j
  simp only [φ, e, n, y, a, b, Expr.either_eval, Expr.eval, Term.val,
    Nat.unpair_pair, hp, hq]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    omega
  · intro h
    exact ⟨f i,g i,rfl,rfl,by omega⟩

def definableDomain (B : Rel) : Domain where
  carrier := {f | DefGraph B f}
  const_mem := by
    intro n
    exact ⟨.eq (.num n) Term.arg.right, fun _ _ => by simp [Expr.eval, Term.val]⟩
  bar_mem := by
    intro f hf
    obtain ⟨p,hp⟩ := DefGraph.zeros hf
    apply DefGraph.binary p.neg
    · intro n
      simp only [Expr.eval, hp]
      omega
    · intro n; omega
  cap_mem := fun _ hf _ hg => DefGraph.cap hf hg
  sign_mem := by
    intro f hf
    obtain ⟨p,hp⟩ := DefGraph.zeros hf
    apply DefGraph.binary p
    · intro n
      simp [hp]
    · exact fun _ => min_le_right _ _
  detect_mem := by
    intro f hf
    obtain ⟨p,hp⟩ := DefGraph.zeros hf
    apply DefGraph.binary
      ((Expr.lt Term.arg.right Term.arg.left).conj (.atArg Term.arg.right p)).ex
    · intro n
      simp [Expr.eval, Term.val, hp, detect_zero]
    · intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact le_trans (min_le_right _ _) ih

theorem individual (B : Rel) (p : Expr) : Coded (definableDomain B) (p.eval B B) := by
  classical
  let f := fun n => if p.eval B B n then 0 else 1
  have h : DefGraph B f :=
    DefGraph.binary p (fun n => by simp [f]) (fun n => by dsimp [f]; split <;> decide)
  exact ⟨⟨f,h⟩, fun n => by simp [f]⟩

theorem no_table (B : Rel) : ¬ HasTruth (definableDomain B) B := by
  rintro ⟨T, ⟨f,hf⟩, hT⟩
  obtain ⟨p,hp⟩ := DefGraph.zeros (B := B) (f := f.val) f.property
  exact undefinable hT p (fun z => (hf z).symm.trans (hp _).symm)

theorem no_truth (B : Rel) : ¬ TruthSets (definableDomain B) :=
  fun h => no_table B (h B (individual B (.probe .arg)))

/-- Restricting an ambient free ultrafilter to zero sets gives a free
functional on any of the real domains considered here. -/
theorem free_exists (D : Domain) : ∃ U, D.FreeUF U := by
  classical
  let E := hyperfilter ℕ
  have he : Free E := fun n => (Set.finite_singleton n).notMem_hyperfilter
  let U := fun x : D.Real => if support x ∈ E then 0 else 1
  have e (x : D.Real) : U x = 0 ↔ support x ∈ E := by simp [U]
  have cap (x y : D.Real) : support (D.cap x y) = support x ∩ support y := by
    ext n
    change max (x.val n) (y.val n) = 0 ↔ x.val n = 0 ∧ y.val n = 0
    omega
  refine ⟨U, ?_⟩
  constructor
  · intro x
    have bar : support (D.bar x) = (support x)ᶜ := by
      ext n
      change 1 - x.val n = 0 ↔ ¬ x.val n = 0
      omega
    rw [e, e, bar, Ultrafilter.compl_mem_iff_notMem]
    exact Classical.em _
  · intro x y
    rw [e, e, cap]
    exact fun h => mem_of_superset h inter_subset_right
  · intro x y
    rw [e, e, e, cap]
    exact fun hx hy => inter_mem hx hy
  · intro x hx n
    obtain ⟨k,hk,h⟩ := Filter.nonempty_of_mem (inter_mem (he.tail (n+1)) ((e x).mp hx))
    exact ⟨k, hk, h⟩
  · intro x
    have hs : support (D.sign x) = support x := by
      ext n
      change min (x.val n) 1 = 0 ↔ x.val n = 0
      omega
    simp [U, hs]

theorem individual_not_joint (B : Rel) :
    (∃ U, (definableDomain B).FreeUF U) ∧
    (∀ p : Expr, Coded (definableDomain B) (p.eval B B)) ∧
    ¬ HasTruth (definableDomain B) B :=
  ⟨free_exists _, individual B, no_table B⟩

end Idempotent_Ultrafilters.Higher.Internal.Truth
