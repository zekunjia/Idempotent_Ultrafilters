module

public import Idempotent_Ultrafilters.JumpFormula
public import Idempotent_Ultrafilters.InternalAbstraction

/-! # Arithmetic relations on coded sorts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

open Encodable

variable {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]

def A (P : α → Prop) : Prop :=
  ∃ φ : Internal.Jump.Formula, ∀ x, P x ↔ φ.eval (fun _ => False) (encode x)

def Fn (f : α → β) : Prop := A (fun t : α × β => f t.1 = t.2)

variable {p q : α → Prop}

theorem A.congr (h : A p) (e : ∀ x, q x ↔ p x) : A q := by
  rw [show q = p from funext fun x => propext (e x)]
  exact h

theorem A.neg (h : A p) : A fun x => ¬ p x := by
  obtain ⟨φ,e⟩ := h
  exact ⟨φ.neg, fun x => not_congr (e x)⟩

theorem A.conj (h : A p) (g : A q) : A fun x => p x ∧ q x := by
  obtain ⟨φ,e⟩ := h
  obtain ⟨ψ,d⟩ := g
  exact ⟨φ.both ψ, fun x => and_congr (e x) (d x)⟩

theorem A.disj (h : A p) (g : A q) : A fun x => p x ∨ q x :=
  (h.neg.conj g.neg).neg.congr fun _ => by tauto

theorem A.imp (h : A p) (g : A q) : A fun x => p x → q x :=
  (h.neg.disj g).congr fun _ => imp_iff_not_or

theorem A.iff (h : A p) (g : A q) : A fun x => p x ↔ q x :=
  ((h.imp g).conj (g.imp h)).congr fun _ => iff_iff_implies_and_implies

theorem A.prim (h : PrimrecPred p) : A p := by
  classical
  obtain ⟨g,hg,e⟩ := Internal.Truth.prim_lift
    (Primrec.ite h (Primrec.const (0 : ℕ)) (Primrec.const 1))
  exact ⟨.pre g hg .zero,fun x => by simp [Internal.Jump.Formula.eval,e]⟩

theorem A.pre {f : β → α} (h : A p) (hf : Primrec f) : A fun x => p (f x) := by
  obtain ⟨φ,e⟩ := h
  obtain ⟨g,hg,d⟩ := Internal.Truth.prim_lift (Primrec.encode.comp hf)
  refine ⟨.pre g hg φ, fun x => ?_⟩
  dsimp only
  rw [e,Internal.Jump.Formula.eval,d]

theorem A.ex {P : α → β → Prop} (h : A (fun t : α × β => P t.1 t.2)) :
    A fun x => ∃ y, P x y := by
  obtain ⟨φ,e⟩ := h
  obtain ⟨ψ,d⟩ := A.prim (Primcodable.mem_range_encode (α := β) |>.comp
    (Primrec.snd.comp Primrec.unpair))
  change ∀ i : ℕ, i.unpair.2 ∈ Set.range (encode : β → ℕ) ↔ ψ.eval (fun _ => False) i at d
  refine ⟨(φ.both ψ).ex, fun x => ?_⟩
  simp only [Internal.Jump.Formula.eval,← d,Nat.unpair_pair,Set.mem_range]
  constructor
  · rintro ⟨y,a⟩
    exact ⟨encode y,(e (x,y)).mp a,y,rfl⟩
  · rintro ⟨_,a,y,rfl⟩
    exact ⟨y,(e (x,y)).mpr a⟩

theorem A.all {P : α → β → Prop} (h : A (fun t : α × β => P t.1 t.2)) :
    A fun x => ∀ y, P x y :=
  (A.ex (P := fun x y => ¬ P x y) h.neg).neg.congr fun _ => by simp

open Internal.Jump

theorem formula_inj : Function.Injective Formula.code := by
  intro p
  induction p with
  | zero => intro q; cases q <;> simp [Formula.code]
  | read => intro q; cases q <;> simp [Formula.code]
  | neg p ih => intro q; cases q <;> simp [Formula.code]; exact fun h => ih h
  | both p q ih jh =>
    intro u
    cases u <;> simp [Formula.code]
    exact fun h k => ⟨ih h,jh k⟩
  | ex p ih => intro q; cases q <;> simp [Formula.code]; exact fun h => ih h
  | pre f hf p ih =>
    intro q
    cases q <;> simp [Formula.code]
    rename_i g hg u
    intro h k
    have e : f = g := by
      funext i
      have a := program_eval hf i
      rw [h,program_eval] at a
      exact (Part.some_injective a).symm
    subst g
    exact ⟨rfl,ih k⟩

theorem A.countable (α : Type) [Primcodable α] : Set.Countable {P : α → Prop | A P} := by
  have : Countable Formula := Function.Injective.countable formula_inj
  let p (φ : Formula) (x : α) := φ.eval (fun _ => False) (encode x)
  apply (Set.countable_range p).mono
  rintro P ⟨φ,e⟩
  exact ⟨φ,funext fun x => propext (e x).symm⟩

end Idempotent_Ultrafilters.Higher.Arith
