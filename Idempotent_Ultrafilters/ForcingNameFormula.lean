module

public import Idempotent_Ultrafilters.ForcingNameValue
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Forcing and truth for first-order set formulas

A domain of names may be restricted before quantifying. The interpreted
domain is its image in the set universe, so aliases of names introduce
no additional individuals. The syntax indexes free variables explicitly.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName

open Set

universe u

inductive Formula : ℕ → Type
  | eq {n} (i j : Fin n) : Formula n
  | mem {n} (i j : Fin n) : Formula n
  | neg {n} (a : Formula n) : Formula n
  | and {n} (a b : Formula n) : Formula n
  | ex {n} (a : Formula (n+1)) : Formula n
  deriving Countable

namespace Formula

variable {P : Type u} {n : ℕ}

/-- Ordinary first-order satisfaction in a set domain. -/
def sat (M : Set ZFSet.{u}) : {n : ℕ} → Formula n → (Fin n → ZFSet.{u}) → Prop
  | _, .eq i j, e => e i = e j
  | _, .mem i j, e => e i ∈ e j
  | _, .neg a, e => ¬a.sat M e
  | _, .and a b, e => a.sat M e ∧ b.sat M e
  | _, .ex a, e => ∃ x ∈ M, a.sat M (Fin.cons x e)

noncomputable def model (D : Set (Name P)) (G : Set P) : Set ZFSet.{u} :=
  (fun x : Name P => x.val G) '' D

noncomputable def eval (G : Set P) (e : Fin n → Name P) : Fin n → ZFSet.{u} := fun i => (e i).val G

theorem eval_cons (G : Set P) (e : Fin n → Name P) (x : Name P) :
    eval G (Fin.cons x e) = Fin.cons (x.val G) (eval G e) := by
  funext i
  cases i using Fin.cases <;> simp [eval]

variable [Preorder P]

/-- The force relation is defined entirely from the poset and the names.
Existential forcing uses a dense set of local witnesses, not a fixed witness. -/
def compile (D : Set (Name P)) : {n : ℕ} → Formula n → (Fin n → Name P) → Assertion P
  | _, .eq i j, e => (e i).equality (e j)
  | _, .mem i j, e => (e i).membership (e j)
  | _, .neg a, e => (a.compile D e).neg
  | _, .and a b, e => (a.compile D e).both (b.compile D e)
  | _, .ex a, e => Assertion.any fun x : D => a.compile D (Fin.cons x.val e)

variable {D : Set (Name P)} {G : Set P} {φ : Formula n} {e : Fin n → Name P}

theorem holds_iff :
    (φ.compile D e).holds G ↔ φ.sat (model D G) (eval G e) := by
  induction φ with
  | eq => simp [compile,sat,eval]
  | mem => simp [compile,sat,eval]
  | neg a ih => simp [compile,sat,ih]
  | and a b ih jh => simp [compile,sat,ih,jh]
  | ex a ih =>
    simp only [compile,sat,Assertion.holds_any,ih,eval_cons]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨_,mem_image_of_mem _ x.property,hx⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      exact ⟨⟨x,hx⟩,he⟩

/-- The truth lemma for the dense requirements of this particular instance. -/
theorem truth (hg : IsFilter G) (hm : Meets G (φ.compile D e).demands) :
    φ.sat (model D G) (eval G e) ↔ ∃ p ∈ G, (φ.compile D e).forces p :=
  holds_iff.symm.trans ((φ.compile D e).truth G hg hm)

theorem compile_small (hd : D.Countable) (hc : ∀ x ∈ D, x.HC) (he : ∀ i, (e i).HC) :
    (φ.compile D e).Small := by
  induction φ with
  | eq i j => exact (he i).equality_small (he j)
  | mem i j => exact (he i).membership_small (he j)
  | neg a ih => exact (ih he).neg
  | and a b ih jh => exact (ih he).both (jh he)
  | ex a ih =>
    rw [compile]
    have : Countable D := hd.to_subtype
    apply Assertion.small_any
    intro x
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => simpa using hc x.val x.property
    | succ i => simpa using he i

/-- Union of the requirements of all first-order formulas with finitely
many name parameters from the specified domain. -/
def catalogue (D : Set (Name P)) : Set (Set P) :=
  ⋃ n, ⋃ a : Formula n, ⋃ v : Fin n → D, (a.compile D (fun i => (v i).val)).demands

theorem catalogue_dense (R) (hr : R ∈ catalogue D) : Dense R := by
  obtain ⟨n,hr⟩ := mem_iUnion.mp hr
  obtain ⟨a,hr⟩ := mem_iUnion.mp hr
  obtain ⟨v,hr⟩ := mem_iUnion.mp hr
  exact (a.compile D (fun i => (v i).val)).dense R hr

theorem catalogue_countable (hd : D.Countable) (hc : ∀ x ∈ D, x.HC) :
    (catalogue D).Countable := by
  have : Countable D := hd.to_subtype
  exact countable_iUnion fun n => countable_iUnion fun a =>
    countable_iUnion fun v => compile_small (φ := a) hd hc fun i => hc _ (v i).property

theorem catalogue_meets (hm : Meets G (catalogue D)) (he : ∀ i, e i ∈ D) :
    Meets G (φ.compile D e).demands := by
  intro R hr
  exact hm R (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨φ,mem_iUnion.mpr
    ⟨fun i => ⟨e i,he i⟩,hr⟩⟩⟩)

/-- Simultaneous forcing theorem for a countable domain of hereditarily
countably branching names. Existence holds through any chosen condition. -/
theorem exists_truth_filter (p : P) (hd : D.Countable) (hc : ∀ x ∈ D, x.HC) :
    ∃ G : Set P, IsFilter G ∧ p ∈ G ∧ Meets G (catalogue D) ∧
      ∀ n (a : Formula n) (v : Fin n → Name P), (∀ i, v i ∈ D) →
        (a.sat (model D G) (eval G v) ↔ ∃ q ∈ G, (a.compile D v).forces q) := by
  obtain ⟨G,hg,hp,hm⟩ := exists_filter p (catalogue_countable hd hc) catalogue_dense
  exact ⟨G,hg,hp,hm,fun _ _ _ hv => truth hg (catalogue_meets hm hv)⟩

end Formula
end Idempotent_Ultrafilters.ForcingName
