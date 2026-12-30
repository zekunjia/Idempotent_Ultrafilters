module

public import Idempotent_Ultrafilters.FefermanToggle

/-! # Permutations of Cohen bits on a finite set of rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse
open scoped Classical

variable {M : Set V} {G : Set (P rows)} {K : V} {h : TransitiveZF M}
  {π : ℕ × ℕ → ℕ × ℕ} {b : ℕ}

def Chart (M : Set V) (π : ℕ × ℕ → ℕ × ℕ) : Prop :=
  ∀ {k} {i j : Env k → ℕ}, Number M i → Number M j →
    Number M (fun u => (π (i u,j u)).1) ∧ Number M (fun u => (π (i u,j u)).2)

namespace Chart

def Large (b : ℕ) (K : V) := K ⊆ rows ∧ ∀ i, i < b → alphabet i ∈ K

theorem flip {i j : ℕ} (inv : Function.Involutive π)
    (fix : ∀ i j, b ≤ i → π (i,j) = (i,j)) (s : Large b K) (a : alphabet i ∈ K) :
    alphabet (π (i,j)).1 ∈ K := by
  by_cases e : (π (i,j)).1 < b
  · exact s.2 _ e
  have f := fix _ (π (i,j)).2 (le_of_not_gt e)
  rw [Prod.mk.eta,inv] at f
  rwa [← f]

noncomputable def move (π : ℕ × ℕ → ℕ × ℕ) (z : V) : V :=
  if e : ∃ x : (ℕ × ℕ) × Bool, bit x.1.1 x.1.2 x.2 = z then
    bit (π e.choose.1).1 (π e.choose.1).2 e.choose.2 else ∅

theorem bit_inj {i j k l : ℕ} {u v : Bool} (e : bit i j u = bit k l v) :
    i = k ∧ j = l ∧ u = v := by
  obtain ⟨e,f⟩ := ZFSet.pair_inj.mp e
  have a := alphabet_inj (ZFSet.pair_inj.mp e).1
  have d := nat_inj (ZFSet.pair_inj.mp e).2
  refine ⟨a,d,?_⟩
  cases u <;> cases v <;> simp [omega_ne,(omega_ne _).symm] at f ⊢

@[simp] theorem move_bit (π : ℕ × ℕ → ℕ × ℕ) (i j : ℕ) (u : Bool) :
    move π (bit i j u) = bit (π (i,j)).1 (π (i,j)).2 u := by
  have e : ∃ x : (ℕ × ℕ) × Bool, bit x.1.1 x.1.2 x.2 = bit i j u := ⟨((i,j),u),rfl⟩
  rw [move,dite_eq_left e]
  obtain ⟨a,c,d⟩ := bit_inj e.choose_spec
  rw [show e.choose = ((i,j),u) from Prod.ext (Prod.ext a c) d]

theorem row_bit {i j : ℕ} {u : Bool} : Row K (bit i j u) ↔ alphabet i ∈ K := by
  constructor
  · rintro ⟨x,mx,_,_,_,_,e⟩
    rwa [← (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp e).1).1]
  intro a
  refine ⟨_,a,_,nat_mem_omega j,_,?_,rfl⟩
  cases u <;> simp [alphabet]

theorem as_bit {z : V} (s : K ⊆ rows) (hz : Row K z) : ∃ i j u, bit i j u = z := by
  obtain ⟨x,mx,j,mj,y,my,e⟩ := hz
  exact (row_iff z).mp ⟨x,s mx,j,mj,y,my,e⟩

variable (inv : Function.Involutive π) (fix : ∀ i j, b ≤ i → π (i,j) = (i,j)) (s : Large b K)

include inv s in
theorem twice {z : V} (hz : Row K z) : move π (move π z) = z := by
  obtain ⟨i,j,u,rfl⟩ := as_bit s.1 hz
  rw [move_bit,move_bit,Prod.mk.eta,inv]

noncomputable def act (inv : Function.Involutive π)
    (fix : ∀ i j, b ≤ i → π (i,j) = (i,j)) (s : Large b K) (p : Condition K) : Condition K where
  val := ZFSet.range (fun z : ↥p.val => move π z.val)
  fin := by
    apply (p.fin.image (move π)).subset
    intro z hz
    obtain ⟨u,e⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,u.property,e⟩
  graph := by
    intro k y z hy hz
    obtain ⟨⟨a,ma⟩,ea⟩ := ZFSet.mem_range.mp hy
    obtain ⟨⟨b,mb⟩,eb⟩ := ZFSet.mem_range.mp hz
    obtain ⟨i,j,u,rfl⟩ := as_bit s.1 (p.row a ma)
    obtain ⟨i',j',v,rfl⟩ := as_bit s.1 (p.row b mb)
    simp only [move_bit] at ea eb
    have t := (ZFSet.pair_inj.mp ea).1.trans (ZFSet.pair_inj.mp eb).1.symm
    have g : (i,j) = (i',j') := inv.injective (Prod.ext
      (alphabet_inj (ZFSet.pair_inj.mp t).1) (nat_inj (ZFSet.pair_inj.mp t).2))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    have e : bit i j u = bit i j v := congrArg (ZFSet.pair _) (p.graph ma mb)
    obtain rfl := (bit_inj e).2.2
    exact (ZFSet.pair_inj.mp (ea.symm.trans eb)).2
  row := by
    intro z hz
    obtain ⟨u,rfl⟩ := ZFSet.mem_range.mp hz
    have r := p.row _ u.property
    obtain ⟨i,j,v,e⟩ := as_bit s.1 r
    rw [← e,move_bit]
    rw [← e] at r
    exact row_bit.mpr (flip (j := j) inv fix s (row_bit.mp r))

theorem image (p : Condition K) (z : V) :
    z ∈ (act inv fix s p).val ↔ ∃ t ∈ p.val, move π t = z := by
  rw [act,ZFSet.mem_range]
  exact ⟨fun ⟨t,e⟩ => ⟨_,t.property,e⟩,fun ⟨t,ht,e⟩ => ⟨⟨t,ht⟩,e⟩⟩

theorem self : Function.Involutive (act inv fix s) := by
  intro p
  apply Condition.inj
  apply ZFSet.ext
  intro z
  rw [image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (image _ _ _ _ _).mp hu
    rwa [twice inv s (p.row _ hv)]
  · exact fun hz => ⟨_,(image _ _ _ _ _).mpr ⟨z,hz,rfl⟩,twice inv s (p.row _ hz)⟩

theorem mono : Monotone (act inv fix s) := by
  intro p q le z hz
  obtain ⟨t,ht,rfl⟩ := (image _ _ _ _ _).mp hz
  exact (image _ _ _ _ _).mpr ⟨_,le ht,rfl⟩

noncomputable def perm : Condition K ≃o Condition K where
  toFun := act inv fix s
  invFun := act inv fix s
  left_inv := self inv fix s
  right_inv := self inv fix s
  map_rel_iff' := by
    intro p q
    change act inv fix s p ≤ act inv fix s q ↔ p ≤ q
    refine ⟨fun e => ?_,fun e => mono inv fix s e⟩
    have m := mono inv fix s e
    rwa [self inv fix s p,self inv fix s q] at m

noncomputable def change : P K ≃o P K :=
  ((iso K).trans (perm inv fix s)).trans (iso K).symm

theorem read (p : P K) :
    Collapse.decode K (change inv fix s p) = act inv fix s (Collapse.decode K p) :=
  (iso K).apply_symm_apply _

end Chart

end Idempotent_Ultrafilters.Universe.Feferman
