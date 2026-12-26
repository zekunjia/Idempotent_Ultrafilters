module

public import Idempotent_Ultrafilters.SelectivePlay
public import Idempotent_Ultrafilters.Character

/-! # Rectangular fusion and generic additivity of rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical symmDiff

variable {p v : UF}

structure Box (v : UF) where
  D : Mask
  large : D ∈ v
  x : Mask
  y : Mask

namespace Box

def start (v : UF) : Box v := ⟨univ,univ_mem,∅,∅⟩

def Has (Q : Box v) (x y : Mask) : Prop := Near Q.D Q.x x ∧ Near Q.D Q.y y

def Inside (Q R : Box v) : Prop := Q.D ⊆ R.D ∧ R.Has Q.x Q.y

theorem Inside.refl (Q : Box v) : Q.Inside Q :=
  ⟨Subset.rfl,Near.refl _ _,Near.refl _ _⟩

theorem Inside.trans {Q R S : Box v} (h : Q.Inside R) (k : R.Inside S) :
    Q.Inside S :=
  ⟨h.1.trans k.1,k.2.1.trans (h.2.1.mono k.1),k.2.2.trans (h.2.2.mono k.1)⟩

theorem fusion (F : ℕ → Box v) (h : ∀ n, (F (n+1)).Inside (F n)) :
    ∃ x y, ∀ n, (F n).Has x y := by
  have ht (i j : ℕ) (e : i ≤ j) : (F j).Inside (F i) := by
    induction j, e using Nat.le_induction with
    | base => exact Inside.refl _
    | succ j _ ih => exact (h j).trans ih
  have aux (g : Box v → Mask)
      (hg : ∀ i j, i ≤ j → Near (F i).D (g (F i)) (g (F j))) :
      ∃ z, ∀ n, Near (F n).D (g (F n)) z := by
    refine ⟨{k | ∃ n, k ∉ (F n).D ∧ k ∈ g (F n)},?_⟩
    intro i k hk
    refine ⟨fun h' => ⟨i,hk,h'⟩,?_⟩
    rintro ⟨j,hj,hm⟩
    rcases le_total i j with e|e
    · exact (hg i j e k hk).mpr hm
    · exact (hg j i e k hj).mp hm
  obtain ⟨x,hx⟩ := aux Box.x (fun i j e => (ht i j e).2.1)
  obtain ⟨y,hy⟩ := aux Box.y (fun i j e => (ht i j e).2.2)
  exact ⟨x,y,fun n => ⟨hx n,hy n⟩⟩

end Box

def Converges (p v : UF) (f : ℕ → Test) := ∀ A, A ∈ v ↔ {n | f n A} ∈ p

private def Bad (f : Test) (Q : Box v) :=
  ∀ x y, Q.Has x y → ¬ (f (x ∆ y) ↔ ¬(f x ↔ f y))

theorem rectangle {f : ℕ → Test} (hp : IsSelective p) (he : Converges p v f) :
    ∃ Q : Box v, {i | ∀ R : Box v, R.Inside Q →
      ∃ x y, R.Has x y ∧ (f i (x ∆ y) ↔ ¬ (f i x ↔ f i y))} ∈ p := by
  let P (Q : Box v) := {i | ∃ R : Box v, R.Inside Q ∧ Bad (f i) R}
  by_contra h
  replace h := not_exists.mp h
  have hP (Q : Box v) : P Q ∈ p := by
    apply mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr (h Q))
    intro i hi
    by_contra hn
    apply hi
    intro R hr
    by_contra ht
    exact hn ⟨R,hr,fun x y hxy he' => ht ⟨x,y,hxy,he'⟩⟩
  have aux (i : ℕ) (Q : Box v) : ∃ R : Box v, R.Inside Q ∧ (i ∈ P Q → Bad (f i) R) := by
    by_cases h' : i ∈ P Q
    · obtain ⟨R,hr,hb⟩ := h'
      exact ⟨R,hr,fun _ => hb⟩
    · exact ⟨Q,.refl Q,fun hi => (h' hi).elim⟩
  choose step hsub hb using aux
  obtain ⟨H,hh,F,_,ha,hs⟩ := hp.play (Box.start v) step P hP
  have hd (i : ℕ) : (F (i+1)).Inside (F i) := by
    by_cases hi : i ∈ H
    · rw [(ha i hi).2]; exact hsub _ _
    · rw [hs i hi]; exact .refl _
  obtain ⟨x,y,ht⟩ := Box.fusion F hd
  let X := {i | f i x} ∆ {i | f i y}
  let Z := {i | f i (x ∆ y)}
  have hz : Z ∈ p ↔ X ∈ p := by
    unfold Z X
    rw [← he,mem_xor,mem_xor,he x,he y]
  have neq : H ⊆ Z ∆ X := by
    intro i hi
    have hr := ht (i+1)
    rw [(ha i hi).2] at hr
    have hbad := hb i (F i) (ha i hi).1 x y hr
    simp only [Z,X,mem_symmDiff,mem_ofPred_eq]
    tauto
  exact (mem_xor p Z X).mp (mem_of_superset hh neq) hz

end Idempotent_Ultrafilters.Selective
