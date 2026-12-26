module

public import Idempotent_Ultrafilters.Ideal
public import Idempotent_Ultrafilters.ArrayRec

/-!
# From an ideal on finite sets to a coherent family

Pairs of indices encode even lists. The bit of a section is read from the
enumeration, not from an additional function on the space of all masks.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set
open scoped Classical

def signed (A : Mask) (e : Bool) := if e then A else Aᶜ

structure Instance where
  X : Set ℕ
  inf : X.Infinite
  test : ℕ → Mask
  comp : ∀ i, ∃ j, test j = (test i)ᶜ
  sect : ∀ i s, ∃ j, test j = sec (test i) s

/-- The tail of the index list after its first pair. -/
def indices : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (i,j) :: a => i :: j :: indices a

def assemble (w : ℕ → ℕ → Word) (i j : ℕ) : List (ℕ × ℕ) → Word
  | [] => w i j
  | (k,m) :: a => glue (w i j) (assemble w k m a)

structure Solution (I : Instance) where
  y : ℕ → ℕ
  inc : StrictMono y
  inside : ∀ i, y i ∈ I.X
  w : ℕ → ℕ → Word
  ends : ∀ i j, i < j → lo (w i j) = y i ∧ hi (w i j) = y j
  bit : ℕ → Bool
  tests : ∀ i j a, (i :: j :: indices a).Pairwise (· < ·) →
    ∀ k ≤ i, assemble w i j a ∈ signed (I.test k) (bit k)

variable {I : Instance} {J : Set Mask} {C : Set ℕ} {A : Mask}

def Solution.sharp (S : Solution I) (i : ℕ) : Mask :=
  {s | ∃ j, I.test j = sec (I.test i) s ∧ S.bit j = true}

def Solution.Sound (S : Solution I) (J : Set Mask) : Prop :=
  ∀ i, Holds J (range S.y) (signed (I.test i) (S.bit i)) ∧
    Holds J (range S.y) (signed (S.sharp i) (S.bit i))

abbrev Family := ∀ I : Instance, Solution I → Prop

def Occurs (R : Family) (A : Mask) (e : Bool) (Y : Set ℕ) : Prop :=
  ∃ I, ∃ S : Solution I, R I S ∧ range S.y = Y ∧
    ∃ i, S.bit i = e ∧ (A = I.test i ∨ A = S.sharp i)

def Total (R : Family) := ∀ I, ∃ S, R I S

def Coherent (R : Family) :=
  ∀ A Y Z, Occurs R A false Y → Occurs R A true Z → (Y ∩ Z).Finite

theorem assemble_glue (l r : ℕ → Word) (i j : ℕ) (a : List (ℕ × ℕ)) :
    assemble (fun k m => glue (l k) (r m)) i j a =
      alternating l r i (j :: indices a) := by
  induction a generalizing i j with
  | nil => rfl
  | cons p a ih =>
    rcases p with ⟨k,m⟩
    rw [assemble, ih, indices, glue_assoc]
    rfl

noncomputable def decision (J : Set Mask) (C : Set ℕ) (A : Mask) : Bool :=
  decide (Holds J C A)

theorem decision_true : decision J C A = true ↔ Holds J C A := by simp [decision]

theorem good_signed (h : ∀ i, Decides J C (I.test i)) (i : ℕ) :
    Good J C (signed (I.test i) (decision J C (I.test i))) := by
  have hd (j : ℕ) (s : Word) : Decides J C (sec (I.test j) s) := by
    obtain ⟨k,hk⟩ := I.sect j s
    rw [← hk]
    exact h k
  unfold signed
  split
  · rename_i e
    exact ⟨decision_true.mp e,hd i⟩
  · rename_i e
    have hn : ¬ Holds J C (I.test i) := mt decision_true.mpr e
    obtain ⟨j,hj⟩ := I.comp i
    refine ⟨(h i).resolve_left hn,?_⟩
    rw [← hj]
    exact hd j

theorem signed_hit (hj : Passing J) (hc : C.Infinite)
    (h : Good J C (signed A (decision J C A))) :
    Holds J C (signed (hit J C A) (decision J C A)) := by
  unfold signed at *
  split at h
  · simpa only [ite_eq_left ‹decision J C A = true›] using h.returns hj
  · rw [ite_eq_right ‹¬ decision J C A = true›]
    apply (h.returns hj).mono hj
    intro s hs hp
    have neg : Holds J C (sec A s)ᶜ := by
      apply Holds.mono (A := sec Aᶜ s) hs hj
      exact fun _ ht h' => ht.2 h'.2
    exact hc (by simpa using Holds.separate hp hj neg)

theorem Passing.solve (hj : Passing J) (I : Instance) :
    ∃ S : Solution I, S.Sound J := by
  obtain ⟨C,hc,hsub,hd⟩ := hj.fusion I.inf I.test
  let d := fun i => decision J C (I.test i)
  let T := fun i => signed (I.test i) (d i) ∩ mx C
  have hg (i : ℕ) : Good J C (signed (I.test i) (d i)) := good_signed (I := I) hd i
  obtain ⟨l,r,har⟩ := array_rec (P := Good J C) (T := T)
    (fun _ _ a b => a.inter hj b) (fun _ a => a.step hj hc)
    (fun i => (hg i).inter hj (hj.good_max C))
  have hy (i : ℕ) : lo (l i) ∈ C := by
    rw [har.meet i]
    exact (har.tested i).2.2
  let S : Solution I :=
    { y := fun i => lo (l i)
      inc := har.increasing
      inside := fun i => hsub (hy i)
      w := fun i j => glue (l i) (r j)
      ends := by
        intro i j hij
        have e := har.separated (s := l i) (t := r j) hij (.inl rfl) (.inr rfl)
        exact ⟨lo_glue e,(hi_glue e).trans (har.meet j).symm⟩
      bit := d
      tests := by
        intro i j a hp k hk
        rw [assemble_glue]
        exact (har.alternating_mem hp hk).1 }
  have he (i : ℕ) : S.sharp i = hit J C (I.test i) := by
    ext s
    constructor
    · rintro ⟨j,hj',hbit⟩
      change Holds J C (sec (I.test i) s)
      rw [← hj']
      exact decision_true.mp hbit
    · intro hs
      obtain ⟨j,hj'⟩ := I.sect i s
      refine ⟨j,hj',decision_true.mpr ?_⟩
      rw [hj']
      exact hs
  have hs : range S.y ⊆ C := range_subset_iff.mpr hy
  refine ⟨S,fun i => ⟨(hg i).1.restrict hj hs,?_⟩⟩
  rw [he]
  exact (signed_hit (A := I.test i) hj hc (hg i)).restrict hj hs

/-- All sound solutions can be used together, with no enumeration of instances. -/
theorem Passing.coherent_family (hj : Passing J) :
    ∃ R : Family, Total R ∧ Coherent R := by
  let R : Family := fun _ S => S.Sound J
  have sound {A : Mask} {Y : Set ℕ} {e : Bool} (ha : Occurs R A e Y) : Holds J Y (signed A e) := by
    obtain ⟨I,S,hS,rfl,i,rfl,he⟩ := ha
    rcases he with rfl | rfl
    · exact (hS i).1
    · exact (hS i).2
  refine ⟨R,hj.solve,?_⟩
  intro B Y Z hy hz
  rw [inter_comm]
  exact Holds.separate (A := B) (sound hz) hj (sound hy)

end Idempotent_Ultrafilters.Words
