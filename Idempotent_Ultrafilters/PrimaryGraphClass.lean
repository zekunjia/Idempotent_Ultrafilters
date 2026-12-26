module

public import Idempotent_Ultrafilters.PrimaryGraph
public import Idempotent_Ultrafilters.CategorySyntax

/-!
# The ordinary arithmetic class

A finite list of fixed predicates can be read by one parameter function.
The converse interpretation uses just one predicate for that function's graph.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Mixed

def OrdinaryDefinition (D : Family) : Prop :=
  ∃ (n r : ℕ) (φ : Formula n (r+1)) (b : Fin n → ℕ) (s : Fin r → Set ℕ),
    φ.Ordinary ∧ ∀ X, X ∈ D ↔ φ.eval ∅ (b, push X s)

namespace Formula.Ordinary

variable {n r : ℕ}

private def castTerm : Term n → Cantor.Term
  | .var i => .var i.val
  | .zero => .num 0
  | .one => .num 1
  | .add t u => .add (castTerm t) (castTerm u)
  | .mul t u => .mul (castTerm t) (castTerm u)

private theorem cast_eval (t : Term n) (B ρ : ℕ → ℕ) :
    (castTerm t).eval B ρ = t.eval (fun i => ρ i.val) := by
  induction t <;> simp [castTerm, Cantor.Term.eval, Term.eval, *]

private def slot : Option ℕ → (ℕ → ℕ) → Set ℕ → Set ℕ
  | none, _, X => X
  | some i, B, _ => {t | B (Nat.pair i t) = 0}

private def member : Option ℕ → Cantor.Term → Cantor.Formula
  | none, t => .input t
  | some i, t => .eq (.param (.pair (.num i) t)) (.num 0)

private theorem member_eval (j : Option ℕ) (t : Cantor.Term) (B ρ : ℕ → ℕ) (X : Set ℕ) :
    (member j t).eval B ρ X ↔ t.eval B ρ ∈ slot j B X := by
  cases j <;> rfl

private theorem translate {φ : Formula n r} (h : φ.Ordinary) (j : Fin r → Option ℕ) :
    ∃ ψ : Cantor.Formula, ∀ (B ρ : ℕ → ℕ) (X : Set ℕ),
      φ.eval ∅ ((fun i => ρ i.val),fun i => slot (j i) B X) ↔ ψ.eval B ρ X := by
  induction φ with
  | atom a =>
    cases a with
    | eq t u =>
      exact ⟨.eq (castTerm t) (castTerm u),fun B ρ X => by
        simp [eval, Atom.eval, Cantor.Formula.eval, cast_eval]⟩
    | lt t u =>
      exact ⟨.lt (castTerm t) (castTerm u),fun B ρ X => by
        simp [eval, Atom.eval, Cantor.Formula.eval, cast_eval]⟩
    | mem t i =>
      exact ⟨member (j i) (castTerm t),fun B ρ X => by
        simp [eval, Atom.eval, member_eval, cast_eval]⟩
    | same i k =>
      refine ⟨((member (j i) (.var 0)).iff' (member (j k) (.var 0))).all,fun B ρ X => ?_⟩
      simp only [eval, Atom.eval,Cantor.Formula.eval_all,Cantor.Formula.eval_iff',
        member_eval, Cantor.Term.eval, Cantor.push]
      exact Set.ext_iff
  | query _ | exSet => exact h.elim
  | neg _ ih =>
    obtain ⟨ψ,e⟩ := ih h j
    exact ⟨ψ.neg,fun B ρ X => not_congr (e B ρ X)⟩
  | conj _ _ ih jh =>
    obtain ⟨ψ,e⟩ := ih h.1 j
    obtain ⟨χ,d⟩ := jh h.2 j
    exact ⟨ψ.conj χ,fun B ρ X => and_congr (e B ρ X) (d B ρ X)⟩
  | @exNat n r _ ih =>
    obtain ⟨ψ,e⟩ := ih h j
    refine ⟨ψ.ex,fun B ρ X => ?_⟩
    simp only [eval, Cantor.Formula.eval]
    apply exists_congr
    intro k
    rw [show push k (fun i : Fin n => ρ i.val) =
        (fun i : Fin (n+1) => Cantor.push k ρ i.val) from by
      funext i
      cases i using Fin.cases <;> rfl]
    exact e B (Cantor.push k ρ) X

theorem definable {φ : Formula n (r+1)} (h : φ.Ordinary)
    (b : Fin n → ℕ) (s : Fin r → Set ℕ) :
    Cantor.Definable {X | φ.eval ∅ (b,push X s)} := by
  classical
  let j := push none (fun i : Fin r => some i.val)
  let B : ℕ → ℕ := fun m => if d : m.unpair.1 < r then
    (if m.unpair.2 ∈ s ⟨m.unpair.1,d⟩ then 0 else 1) else 0
  let ρ : ℕ → ℕ := fun i => if d : i < n then b ⟨i,d⟩ else 0
  obtain ⟨ψ,e⟩ := translate h j
  refine ⟨ψ,B,ρ,Set.ext fun X => ?_⟩
  have slots : (fun i => slot (j i) B X) = push X s := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      ext t
      change B (Nat.pair i.val t) = 0 ↔ t ∈ s i
      simp [B,i.isLt]
  have args : (fun i : Fin n => ρ i.val) = b := by funext i; simp [ρ,i.isLt]
  simpa only [Set.mem_ofPred_eq,slots,args] using e B ρ X

end Formula.Ordinary

theorem arithmetic_iff_ordinary (D : Family) : Cantor.Arithmetic D ↔ OrdinaryDefinition D := by
  constructor
  · intro h
    obtain ⟨p,B,hp,e⟩ := (Primary.arithmetic_iff_noOracle D).mp h
    obtain ⟨φ,hφ,f⟩ := hp.ordinary 0
    refine ⟨0,1,φ,Fin.elim0,push (Primary.Graph.table B) Fin.elim0,hφ,fun X => ?_⟩
    exact (e (pure 0) X).trans (f (pure 0) X B Fin.elim0)
  · rintro ⟨n,r,φ,b,s,hφ,e⟩
    rw [show D = {X | φ.eval ∅ (b,push X s)} from Set.ext e]
    exact (hφ.definable b s).arithmetic

end Idempotent_Ultrafilters.Mixed
