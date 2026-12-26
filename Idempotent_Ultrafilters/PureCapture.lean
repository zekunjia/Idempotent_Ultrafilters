module

public import Idempotent_Ultrafilters.PureBarrier

/-! # Propagating acceptance through a selective reservoir -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Pure

open Set

variable {w F : Mixed.Family} {D : V} {s A : Set ℕ}

def PicksNumbers (M : Set V) (w : Mixed.Family) :=
  ∀ P : ℕ → Set ℕ → Prop,
    (∀ {k : ℕ} {i : Env k → ℕ} {b : Env k → Set ℕ}, Number M i → RealTerm M b →
      Definable M fun e => P (i e) (b e)) →
    (∀ i, ∃ B ∈ w, P i B) →
    ∃ A ∈ w, ∀ i ∈ A, ∃ B ∈ w, P i B ∧ ∀ j ∈ A, i < j → j ∈ B

def PicksStems (M : Set V) (w : Mixed.Family) :=
  ∀ P : Set ℕ → Set ℕ → Prop,
    (∀ {k : ℕ} {s b : Env k → Set ℕ}, RealTerm M s → RealTerm M b →
      Definable M fun e => P (s e) (b e)) →
    (∀ s : Set ℕ, s.Finite → ∃ B ∈ w, P s B) →
    ∃ A ∈ w, ∀ i ∈ A, ∀ s ⊆ Iic i, ∃ B ∈ w, P s B ∧ ∀ j ∈ A, i < j → j ∈ B

theorem Captured.previous (h : TransitiveZF M) (hw : family w ∈ M)
    (hf : family F ∈ M) (hu : Mixed.FreeOn (reals M) w) (hn : PicksNumbers M w)
    (hs : s.Finite) (hgood : Next M w F s ∈ w) : Captured M w F s := by
  let P (i : ℕ) (A : Set ℕ) :=
    Captured M w F (insert i s) → Galvin.Accept M F (insert i s) A
  obtain ⟨A,ha,hit⟩ := hn P (by
    intro k i b hi hb
    have r : RealTerm M (fun _ : Env k => s) := Term.param (Two.finite_real h hs)
    have t := Galvin.insert_term h hi r
    exact (captured_def h hw hf hu t).imp (Galvin.accept_def h hf t hb)) (by
    intro i
    by_cases e : Captured M w F (insert i s)
    · obtain ⟨B,hb,hB⟩ := e
      exact ⟨B,hb,fun _ => hB⟩
    exact ⟨_,hu.univ,fun q => (e q).elim⟩)
  refine ⟨_,hu.inter ha hgood,?_⟩
  intro X hX sub hi
  obtain ⟨j,hj,mj⟩ := Ramp.minimum hi
  obtain ⟨B,_,hB,q⟩ := hit j (sub hj).1
  have hi' : (X ∩ Ioi j).Infinite :=
    by
      apply (hi.sdiff (finite_Iic j)).mono
      exact fun _ hx => ⟨hx.1,Nat.lt_of_not_ge hx.2⟩
  obtain ⟨n,hn⟩ := hB (sub hj).2 (X ∩ Ioi j) (inter_mem_reals h hX (tail_mem_reals h (j+1)))
    (fun i hx => q i (sub hx.1).1 hx.2) hi'
  rw [restore_first hj mj s n] at hn
  exact ⟨_,hn⟩

theorem bad_tail (h : TransitiveZF M) (hw : family w ∈ M) (hf : family F ∈ M)
    (hu : Mixed.FreeOn (reals M) w) (hn : PicksNumbers M w) (ht : PicksStems M w) :
    ∃ A ∈ w, ∀ i ∈ A, ∀ t ⊆ Iic i, ¬ Captured M w F t →
      ∀ j ∈ A, i < j → ¬ Captured M w F (insert j t) := by
  let P (t B : Set ℕ) := ¬ Captured M w F t → ∀ j ∈ B, j ∉ Next M w F t
  obtain ⟨A,ha,hit⟩ := ht P (by
    intro k t b a y
    apply (captured_def h hw hf hu a).neg.imp
    apply allNat h
    have j := (first M k).num h
    exact (FilterTest.digit j y.weaken).imp
      (FilterTest.digit j (next_term h hw hf hu a).weaken).neg) (by
    intro t ft
    have q : RealTerm M (fun _ : Env 0 => t) := Term.param (Two.finite_real h ft)
    have m := (next_term h hw hf hu q).closed Fin.elim0 (fun i => Fin.elim0 i)
    rcases hu.either _ m with e|e
    · exact ⟨_,hu.univ,fun b => (b (Captured.previous h hw hf hu hn ft e)).elim⟩
    · exact ⟨_,e,fun _ _ hj => hj⟩)
  refine ⟨A,ha,fun i hi t tl bt j hj ij => ?_⟩
  obtain ⟨B,_,hB,p⟩ := hit i hi t tl
  exact hB bt j (p j hj ij)

theorem last_before {i j : ℕ} (hi : i ∈ A) (ij : i < j) :
    ∃ k ∈ A, i ≤ k ∧ k < j ∧ ∀ l ∈ A, l < j → l ≤ k := by
  let B := A ∩ Iio j
  have hb : B.Finite := (finite_Iio _).subset inter_subset_right
  have hiB : i ∈ hb.toFinset := hb.mem_toFinset.mpr ⟨hi,ij⟩
  let k := hb.toFinset.max' ⟨i,hiB⟩
  have hk : k ∈ B := hb.mem_toFinset.mp (Finset.max'_mem _ _)
  have q (l) (hl : l ∈ B) : l ≤ k := Finset.le_max' _ l (hb.mem_toFinset.mpr hl)
  exact ⟨k,hk.1,q i ⟨hi,ij⟩,hk.2,fun l hl lt => q l ⟨hl,lt⟩⟩

end Pure

end Idempotent_Ultrafilters.Universe
