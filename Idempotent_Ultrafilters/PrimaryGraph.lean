module

public import Idempotent_Ultrafilters.PrimaryGraphTerm

/-!
# Uniform formulas for numerical evaluation and oracle-free tests

The two set slots hold the graph of the first stream (or the input set
itself in the binary version) and the graph of the second stream. Slot
zero among the numbers holds the output in a graph formula.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary

open Constructible (Ctx T S)
open Mixed (push)

namespace Graph

variable {A : Type} {c : Ctx A} {X : A → Set ℕ} {B : A → ℕ → ℕ}
  {l : A → List ℕ} {n : ℕ}

theorem satisfaction {p : Formula} (h : p.NoOracle) (U : Ultrafilter ℕ)
    (hx : S c X) (hb : Read c B) (hv : Vars c l) :
    D c fun a => p.eval U (bits (X a)) (B a) (l a) := by
  induction p generalizing A with
  | equal t s =>
    have e : D c fun a => ∃ i, t.baire (Term.digit ∘ bits (X a)) (B a) (l a) = i ∧
        s.baire (Term.digit ∘ bits (X a)) (B a) (l a) = i := by
      apply D.ex
      exact (test t (.zeros hx.num) hb.num hv.num T.var).conj
        (test s (.zeros hx.num) hb.num hv.num T.var)
    exact e.congr fun a => by simp [Formula.eval,Term.baire_digit,eq_comm]
  | ask _ => exact False.elim h
  | neg _ ih => exact (ih h hx hb hv).neg
  | conj _ _ ih jh => exact (ih h.1 hx hb hv).conj (jh h.2 hx hb hv)
  | ex p ih =>
    rw [show (fun a => p.ex.eval U (bits (X a)) (B a) (l a)) =
        (fun a => ∃ i, p.eval U (bits (X a)) (B a) (i :: l a)) from rfl]
    apply D.ex
    exact ih h hx.num hb.num (hv.num.cons T.var)

def view (n : ℕ) (X Y : A → Set ℕ) : Ctx ((Fin n → ℕ) × A) where
  n := n
  r := 2
  env p v := v.1 = p.1 ∧ v.2 = push (X p.2) (push (Y p.2) Fin.elim0)

variable (X Y : A → Set ℕ)

theorem left : S (view n X Y) (fun a => X a.2) :=
  ⟨(0 : Fin 2),fun _ _ h _ => by rw [h.2]; rfl⟩

theorem right : S (view n X Y) (fun a => Y a.2) :=
  ⟨(1 : Fin 2),fun _ _ h _ => by rw [h.2]; rfl⟩

theorem params : Vars (view n X Y) fun a => List.ofFn a.1 := by
  intro i
  by_cases e : i < n
  · refine ⟨.var ⟨i,e⟩,fun a v h => ?_⟩
    change v.1 ⟨i,e⟩ = (List.ofFn a.1).getD i 0
    rw [h.1,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa),List.getElem_ofFn]
    rfl
  · refine ⟨.zero,fun a _ _ => ?_⟩
    change 0 = (List.ofFn a.1).getD i 0
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (List.ofFn a.1).length ≤ i
      from by simpa using Nat.le_of_not_gt e)]

theorem graph {f g : A → ℕ → ℕ}
    (hx : Read (view n X Y) fun a => f a.2) (hb : Read (view n X Y) fun a => g a.2)
    (t : Term) : ∃ φ : Mixed.Formula (n+1) 2, φ.Ordinary ∧
      ∀ (a : A) (ρ : Fin n → ℕ) (y : ℕ),
        t.baire (f a) (g a) (List.ofFn ρ) = y ↔
          φ.eval ∅ (push y ρ,push (X a) (push (Y a) Fin.elim0)) := by
  obtain ⟨φ,hφ,e⟩ := test t hx.num hb.num (params X Y).num T.var
  refine ⟨φ,hφ,fun a ρ y => ?_⟩
  exact e ((ρ,a),y) (push y ρ,push (X a) (push (Y a) Fin.elim0)) ⟨⟨rfl,rfl⟩,rfl⟩

end Graph

open Graph

theorem Term.baire_graph (t : Term) (n : ℕ) :
    ∃ φ : Mixed.Formula (n+1) 2, φ.Ordinary ∧
      ∀ X B (ρ : Fin n → ℕ) (y : ℕ),
        t.baire X B (List.ofFn ρ) = y ↔
          φ.eval ∅ (push y ρ,push (table X) (push (table B) Fin.elim0)) := by
  let P := fun a : (ℕ → ℕ) × (ℕ → ℕ) => table a.1
  let Q := fun a : (ℕ → ℕ) × (ℕ → ℕ) => table a.2
  obtain ⟨φ,hφ,e⟩ := graph (n := n) (f := Prod.fst) (g := Prod.snd) P Q
    (.graph (left P Q)) (.graph (right P Q)) t
  exact ⟨φ,hφ,fun X B => e (X,B)⟩

theorem Term.eval_graph (t : Term) (n : ℕ) :
    ∃ φ : Mixed.Formula (n+1) 2, φ.Ordinary ∧
      ∀ X B (ρ : Fin n → ℕ) (y : ℕ),
        t.eval (bits X) B (List.ofFn ρ) = y ↔
          φ.eval ∅ (push y ρ,push X (push (table B) Fin.elim0)) := by
  let P := fun a : Set ℕ × (ℕ → ℕ) => a.1
  let Q := fun a : Set ℕ × (ℕ → ℕ) => table a.2
  obtain ⟨φ,hφ,e⟩ := graph (n := n) (f := fun a => Term.digit ∘ bits (P a)) (g := Prod.snd) P Q
    (.zeros (left P Q)) (.graph (right P Q)) t
  exact ⟨φ,hφ,fun X B ρ y => by rw [← t.baire_digit]; exact e (X,B) ρ y⟩

theorem Formula.NoOracle.ordinary {p : Formula} (h : p.NoOracle) (n : ℕ) :
    ∃ φ : Mixed.Formula n 2, φ.Ordinary ∧
      ∀ U X B (ρ : Fin n → ℕ), p.eval U (bits X) B (List.ofFn ρ) ↔
        φ.eval ∅ (ρ,push X (push (table B) Fin.elim0)) := by
  let P := fun a : Set ℕ × (ℕ → ℕ) => a.1
  let Q := fun a : Set ℕ × (ℕ → ℕ) => table a.2
  obtain ⟨φ,hφ,e⟩ := satisfaction (B := fun a => a.2.2) h (pure 0) (left P Q)
    (.graph (right P Q)) (params (n := n) P Q)
  refine ⟨φ,hφ,fun U X B ρ => (h.change U (pure 0) _ _ _).trans ?_⟩
  exact e (ρ,X,B) (ρ,push X (push (table B) Fin.elim0)) ⟨rfl,rfl⟩

end Idempotent_Ultrafilters.Primary
