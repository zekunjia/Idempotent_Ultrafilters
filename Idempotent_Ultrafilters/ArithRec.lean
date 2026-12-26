module

public import Idempotent_Ultrafilters.ArithMaps
public import Mathlib.Computability.Primrec.List

/-!
# Uniform recursion and minimization on arithmetic graphs

A finite trace witnesses each instance of primitive recursion. The step
map may itself be arithmetic rather than primitive recursive. Unbounded
search is totalized by returning zero in the absence of a witness.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith

variable {α : Type} [Primcodable α]

private theorem recursion_graph (x : ℕ) (f : ℕ → ℕ → ℕ) (n z : ℕ) :
    Nat.rec (motive := fun _ => ℕ) x f n = z ↔
      ∃ l : List ℕ, x = l.getI 0 ∧ l.getI n = z ∧
        ∀ i < n, f i (l.getI i) = l.getI (i+1) := by
  let g := Nat.rec (motive := fun _ => ℕ) x f
  constructor
  · rintro rfl
    let l := List.ofFn (fun j : Fin (n+1) => g j.val)
    have e (i : ℕ) (hi : i ≤ n) : l.getI i = g i := by
      rw [List.getI_eq_getElem l (by simpa only [l,List.length_ofFn] using Nat.lt_succ_of_le hi)]
      simp only [l,List.getElem_ofFn]
    refine ⟨l,(e 0 (Nat.zero_le _)).symm,e n le_rfl,fun i hi => ?_⟩
    rw [e i hi.le,e (i+1) hi]
  · rintro ⟨l,hx,hz,step⟩
    have e (i : ℕ) (hi : i ≤ n) : g i = l.getI i := by
      induction i with
      | zero => exact hx
      | succ i ih =>
        exact (congrArg (f i) (ih (Nat.le_of_succ_le hi))).trans (step i hi)
    exact (e n le_rfl).trans hz

theorem Fn.recursion {x : α → ℕ} {f : α → ℕ → ℕ → ℕ} (hx : Fn x)
    (hf : Fn fun t : α × ℕ × ℕ => f t.1 t.2.1 t.2.2) :
    Fn fun t : α × ℕ => Nat.rec (motive := fun _ => ℕ) (x t.1) (f t.1) t.2 := by
  let P (t : (α × ℕ) × ℕ) (l : List ℕ) :=
    x t.1.1 = l.getI 0 ∧ l.getI t.1.2 = t.2 ∧
      ∀ i < t.1.2, f t.1.1 i (l.getI i) = l.getI (i+1)
  have hp : A fun a : ((α × ℕ) × ℕ) × List ℕ => P a.1 a.2 := by
    unfold P
    have arg : Primrec (fun a : ((α × ℕ) × ℕ) × List ℕ => a.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have bound : Primrec (fun a : ((α × ℕ) × ℕ) × List ℕ => a.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    apply (A.equal (hx.pre arg) (Fn.prim (Primrec.list_getI.comp Primrec.snd
      (Primrec.const 0)))).conj
    apply (A.prim (Primrec.eq.comp (Primrec.list_getI.comp Primrec.snd bound)
      (Primrec.snd.comp Primrec.fst))).conj
    apply A.all
    apply (A.prim (Primrec.nat_lt.comp Primrec.snd (bound.comp Primrec.fst))).imp
    have l : Primrec (fun a : (((α × ℕ) × ℕ) × List ℕ) × ℕ => a.1.2) :=
      Primrec.snd.comp Primrec.fst
    exact A.equal (hf.pre ((arg.comp Primrec.fst).pair
      (Primrec.snd.pair (Primrec.list_getI.comp l Primrec.snd))))
      (Fn.prim (Primrec.list_getI.comp l (Primrec.succ.comp Primrec.snd)))
  exact (A.ex (P := P) hp).congr fun _ => recursion_graph _ _ _ _

noncomputable def leastZero (g : ℕ → ℕ) : ℕ := by
  classical
  exact if h : ∃ i, g i = 0 then Nat.find h else 0

variable {g : ℕ → ℕ} {i : ℕ}

theorem search_spec (h : ∃ i, g i = 0) : g (leastZero g) = 0 := by
  rw [leastZero,dite_eq_left h]
  exact Nat.find_spec h

theorem search_min (hi : g i = 0) : leastZero g ≤ i := by
  rw [leastZero,dite_eq_left (show ∃ i, g i = 0 from ⟨i,hi⟩)]
  exact Nat.find_min' _ hi

theorem search_none (h : ∀ i, g i ≠ 0) : leastZero g = 0 := by
  rw [leastZero,dite_eq_right (not_exists.mpr h)]

theorem search_graph (g : ℕ → ℕ) (i : ℕ) : leastZero g = i ↔
    (g i = 0 ∧ ∀ j < i, g j ≠ 0) ∨ (i = 0 ∧ ∀ j, g j ≠ 0) := by
  constructor
  · rintro rfl
    by_cases h : ∃ j, g j = 0
    · exact Or.inl ⟨search_spec h,fun _ lt e => (not_le.mpr lt) (search_min e)⟩
    · exact Or.inr ⟨search_none (not_exists.mp h),not_exists.mp h⟩
  · rintro (⟨hi,hm⟩|⟨rfl,h⟩)
    · exact le_antisymm (search_min hi) (le_of_not_gt fun lt =>
        hm _ lt (search_spec ⟨i,hi⟩))
    · exact search_none h

theorem Fn.search {f : α → ℕ → ℕ} (hf : Fn fun t : α × ℕ => f t.1 t.2) :
    Fn fun a => leastZero (f a) := by
  have zero : A (fun t : α × ℕ => f t.1 t.2 = 0) :=
    A.equal hf (Fn.prim (Primrec.const 0))
  have neg : A (fun t : (α × ℕ) × ℕ => f t.1.1 t.2 ≠ 0) :=
    zero.neg.pre ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have minimal : A (fun t : α × ℕ => ∀ j < t.2, f t.1 j ≠ 0) :=
    A.all (P := fun (t : α × ℕ) j => j < t.2 → f t.1 j ≠ 0)
      ((A.prim (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).imp neg)
  have none : A (fun t : α × ℕ => ∀ j, f t.1 j ≠ 0) :=
    A.all (P := fun (t : α × ℕ) j => f t.1 j ≠ 0) neg
  have eq : A (fun t : α × ℕ => t.2 = 0) :=
    A.prim (Primrec.eq.comp Primrec.snd (Primrec.const 0))
  exact ((zero.conj minimal).disj (eq.conj none)).congr fun _ => search_graph _ _

end Idempotent_Ultrafilters.Higher.Arith
