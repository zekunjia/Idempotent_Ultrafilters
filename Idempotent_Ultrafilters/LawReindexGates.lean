module

public import Idempotent_Ultrafilters.LawReindexPrograms

/-! # Simultaneous test evaluation of all ground programs

Each numerical program has a single evaluation on a sheet. The conull
event is chosen over programs, not over the potentially many external
trees or enumerations having those programs.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set MeasureTheory Filter Words
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Program

variable (P : Program N) (d : System N W v R)

noncomputable def gateLabel (i : ℕ) : Member d.B :=
  ⟨_,((P.result d).label P.inside (P.values_mem d) P.founded i).1⟩

noncomputable def assign (i : ℕ)
    (prev : ∀ j, edge P.raw j i → Set (Sheet d.B)) : Set (Sheet d.B) :=
  if opcode P.raw i = 0 then ∅
  else if opcode P.raw i = 1 then {y | y (.inl (port P.raw i 0)) = true}
  else if h : opcode P.raw i = 2 then
    (⋃ k, prev (port P.raw i k) ⟨h.ge,k,rfl⟩)ᶜ
  else {y | y (.inr (P.gateLabel d i,none)) = true}

noncomputable def display : ℕ → Set (Sheet d.B) :=
  P.founded.fix (C := fun _ => Set (Sheet d.B)) (P.assign d)

theorem display_eq (i : ℕ) : P.display d i =
    if opcode P.raw i = 0 then ∅
    else if opcode P.raw i = 1 then {y | y (.inl (port P.raw i 0)) = true}
    else if opcode P.raw i = 2 then (⋃ k, P.display d (port P.raw i k))ᶜ
    else {y | y (.inr (P.gateLabel d i,none)) = true} := by
  conv => lhs; rw [display,WellFounded.fix_eq,assign]
  by_cases a : opcode P.raw i = 2 <;> simp [display,a]

theorem displays (i : ℕ) : d.Meaning (readAt (P.values d) i) (P.display d i) := by
  induction i using P.founded.induction with
  | h i ih =>
    rw [P.result d i,step,display_eq]
    split
    · exact d.visible_empty.meaning
    split
    · exact (d.seed_visible _).meaning
    split
    · rename_i he
      apply System.Meaning.compl
      apply System.Meaning.merge (inputs_mem d.model P.inside (P.values_mem d) i)
      intro j
      rw [input_at]
      exact ih _ ⟨he.ge,j,rfl⟩
    exact (d.answer_visible (P.gateLabel d i)).meaning

def Evaluates (y : Sheet d.B) : Prop :=
  ∀ m, y ∈ P.display d (port P.raw 0 m) ↔ y (.inr (P.tag d,some m)) = true

theorem all_evaluate (hm : N.Countable) :
    ∀ᵐ y ∂d.law.toMeasure, ∀ Q : Program N, Q.Evaluates d y := by
  let f : Program N → N := fun Q => ⟨Q.raw,Q.inside⟩
  let : Countable N := hm.to_subtype
  let : Countable (Program N) := Function.Injective.countable
    (show Function.Injective f from fun _ _ eq => raw_inj (congrArg Subtype.val eq))
  apply ae_all_iff.mpr
  intro Q
  apply ae_all_iff.mpr
  intro m
  have t := (System.Visible.row d (Q.tag d) m).meaning
  rw [Q.tag_row d] at t
  exact (Q.displays d _).unique t

end Program

namespace Encoding

variable (E : Encoding) (c : Word ↪ ℕ) (d : System N W v R)

/-- Only slots for present children are examined. -/
noncomputable def responses (y : Sheet d.B) (u : Law.Term) : Bool :=
  if m : E.raw c u ∈ N then y (.inr ((E.program c u m).tag d,none)) else false

def Children (N : Set V) (t : Law.Term) :=
  ∀ n u, t.child n = some u → E.raw c u ∈ N

private theorem fill_correct (t : Law.Term) (mt : E.raw c t ∈ N) (a : E.Children c N t)
    (y : Sheet d.B) (q : Tree ℕ) {i : ℕ} (eq : E.node t i = Tree.fill t q) :
    y ∈ (E.program c t mt).display d i ↔
      Tree.holds (fun w => y (.inl (c w))) (E.responses c d y) (Tree.fill t q) := by
  let P := E.program c t mt
  have op (k : ℕ) : opcode P.raw k = (E.node t k).instruction := E.op c t k
  change y ∈ P.display d i ↔ _
  induction q generalizing i with
  | zero =>
    rw [P.display_eq,op]
    simp [eq,Tree.fill,Tree.instruction,Tree.holds]
  | bit w =>
    rw [P.display_eq,op]
    simp only [Tree.fill] at eq
    have h : port P.raw i 0 = c w := E.atom c t eq
    simp [eq,Tree.fill,Tree.instruction,Tree.holds,h]
  | ask n =>
    rw [P.display_eq,op]
    rw [Tree.fill] at eq ⊢
    cases h : t.child n with
    | none =>
      rw [h] at eq
      simp [eq,Tree.instruction,Tree.holds]
    | some u =>
      have hu := a n u h
      have e : E.node t i = .ask u := by simpa only [h,Option.map_some,Option.getD_some] using eq
      have tag : P.gateLabel d i = (E.program c u hu).tag d :=
        Subtype.ext (P.tag_at d (E.subtree c t (by rw [e,node_root])))
      simp [e,Tree.instruction,Tree.holds,responses,hu,tag]
  | nor g ih =>
    rw [P.display_eq,op]
    have port_eq (m) : port P.raw i m = extend i m :=
      E.branch c t (by rw [eq]; exact le_rfl) m
    simp only [Tree.fill] at eq ⊢
    simp [eq,Tree.instruction,Tree.holds]
    refine forall_congr' fun m => not_congr (ih m ?_)
    rw [port_eq,node_extend,eq]
    rfl

theorem evaluated (t : Law.Term) (mt : E.raw c t ∈ N) (a : E.Children c N t)
    {y : Sheet d.B} (ok : (E.program c t mt).Evaluates d y) (m : ℕ) :
    t.test (((fun w => y (.inl (c w))),
      fun n => ((t.child n).map (E.responses c d y)).getD false),m) =
      y (.inr ((E.program c t mt).tag d,some m)) := by
  have u := E.fill_correct c d t mt a y (E.test t m)
    (i := port (E.raw c t) 0 m)
    (by rw [E.branch c t (by simp [Tree.instruction]),node_extend,node_root]; rfl)
  rw [Tree.holds_fill] at u
  exact Bool.eq_iff_iff.mpr (((E.correct _ _ _).symm.trans u.symm).trans (ok m))

end Encoding

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
