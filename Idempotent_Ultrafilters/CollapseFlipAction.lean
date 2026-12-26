module

public import Idempotent_Ultrafilters.CollapsePerm

/-! # A simultaneous interchange of two values on the tail of one row -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse.Flip

open ForcingName Block
open scoped Classical

variable {K X Y z : V} {i : ℕ}

noncomputable def toggle (X : V) (b : ℕ) (Y : V) (i : ℕ) (z : V) : V :=
  if Y = X ∧ b ≤ i then
    if z = nat 0 then nat 1 else if z = nat 1 then nat 0 else z
  else z

private theorem ne : nat 0 ≠ nat 1 := fun e => Nat.zero_ne_one (nat_inj e)

theorem toggle_mem (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (b : ℕ) (hz : z ∈ Y) :
    toggle X b Y i z ∈ Y := by
  unfold toggle
  split
  next e =>
    rw [e.1] at hz ⊢
    split_ifs <;> assumption
  exact hz

theorem toggle_twice (X : V) (b : ℕ) (Y : V) (i : ℕ) :
    Function.Involutive (toggle X b Y i) := by
  intro z
  by_cases hz : z = nat 0
  · subst z
    by_cases ht : Y = X ∧ b ≤ i <;> simp [toggle,ht,ne.symm]
  by_cases he : z = nat 1
  · subst z
    by_cases ht : Y = X ∧ b ≤ i <;> simp [toggle,ht,ne.symm]
  simp [toggle,hz,he]

theorem bit (X : V) {b i : ℕ} (hi : b ≤ i) (u : Bool) :
    toggle X b X i (nat u.toNat) = nat (!u).toNat := by
  cases u <;> simp [toggle,hi,ne.symm]

noncomputable def move (X : V) (b : ℕ) (v : V) :=
  let d := Block.decode v
  entry d.row d.index (toggle X b d.row d.index d.payload)

theorem move_entry (X Y : V) (b i : ℕ) (z : V) :
    move X b (entry Y i z) = entry Y i (toggle X b Y i z) := by
  have hinj : Function.Injective Block.encode := by
    rintro ⟨Y,i,y⟩ ⟨Z,j,z⟩ e
    simpa only [Block.encode,entry_inj,Item.mk.injEq] using e
  have e : Block.decode (entry Y i z) = ⟨Y,i,z⟩ :=
    Function.leftInverse_invFun hinj ⟨Y,i,z⟩
  simp only [move,e]

noncomputable def moved (X : V) (b : ℕ) (p : Condition K) :=
  ZFSet.range (fun z : {a : V // a ∈ p.val} => move X b z.val)

theorem mem_moved (X : V) (b : ℕ) (p : Condition K) (v : V) :
    v ∈ moved X b p ↔ ∃ Y i z, entry Y i z ∈ p.val ∧ entry Y i (toggle X b Y i z) = v := by
  rw [moved,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨Y,_,n,z,_,rfl⟩ := item p ha
    exact ⟨Y,n,z,ha,(move_entry _ _ _ _ _).symm⟩
  · rintro ⟨Y,n,z,he,rfl⟩
    exact ⟨⟨_,he⟩,move_entry _ _ _ _ _⟩

variable (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (b : ℕ)

noncomputable def action (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (b : ℕ)
    (p : Condition K) : Condition K where
  val := moved X b p
  fin := by
    apply (p.fin.image (move X b)).subset
    intro z hz
    obtain ⟨i,e⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,i.property,e⟩
  graph := by
    intro x y z hy hz
    obtain ⟨Y,i,u,hu,eu⟩ := (mem_moved _ _ _ _).mp hy
    obtain ⟨Z,j,v,hv,ev⟩ := (mem_moved _ _ _ _).mp hz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eu
    obtain ⟨e,rfl⟩ := ZFSet.pair_inj.mp ev
    obtain ⟨rfl,ee⟩ := ZFSet.pair_inj.mp e
    obtain rfl := nat_inj ee
    rw [p.graph hu hv]
  row := by
    intro z hz
    obtain ⟨Y,i,u,hu,rfl⟩ := (mem_moved _ _ _ _).mp hz
    obtain ⟨Z,hZ,j,v,hv,e⟩ := item p hu
    obtain ⟨rfl,rfl,rfl⟩ := entry_inj.mp e
    exact ⟨_,hZ,_,nat_mem_omega _,_,toggle_mem h0 h1 b hv,rfl⟩

theorem image (p : Condition K) (v : V) :
    v ∈ (action h0 h1 b p).val ↔
      ∃ Y i z, entry Y i z ∈ p.val ∧ entry Y i (toggle X b Y i z) = v :=
  mem_moved _ _ _ _

theorem mem_action (p : Condition K) (Y : V) (i : ℕ) (z : V) :
    entry Y i z ∈ (action h0 h1 b p).val ↔ entry Y i (toggle X b Y i z) ∈ p.val := by
  rw [image]
  constructor
  · rintro ⟨Z,j,u,hu,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := entry_inj.mp e
    rwa [toggle_twice X b Z j u]
  · exact fun he => ⟨_,_,_,he,by rw [toggle_twice X b Y i z]⟩

theorem involutive : Function.Involutive (action (K := K) h0 h1 b) := by
  intro p
  apply Condition.inj
  ext z
  constructor
  · intro hz
    obtain ⟨Y,_,i,u,_,rfl⟩ := item _ hz
    rwa [mem_action,mem_action,toggle_twice] at hz
  · intro hz
    obtain ⟨Y,_,i,u,_,rfl⟩ := item p hz
    rwa [mem_action,mem_action,toggle_twice]

theorem monotone : Monotone (action (K := K) h0 h1 b) := by
  intro p q hpq z hz
  obtain ⟨Y,i,u,he,e⟩ := (image h0 h1 b _ _).mp hz
  exact (image h0 h1 b _ _).mpr ⟨Y,i,u,hpq he,e⟩

noncomputable def perm (K : V) (h0 : nat 0 ∈ X) (h1 : nat 1 ∈ X) (b : ℕ) :
    Condition K ≃o Condition K where
  toFun := action h0 h1 b
  invFun := action h0 h1 b
  left_inv := involutive h0 h1 b
  right_inv := involutive h0 h1 b
  map_rel_iff' := by
    intro p q
    change action h0 h1 b p ≤ action h0 h1 b q ↔ p ≤ q
    refine ⟨fun he => ?_,fun he => monotone h0 h1 b he⟩
    have hm := monotone h0 h1 b he
    rwa [involutive h0 h1 b p,involutive h0 h1 b q] at hm

theorem fixed (p : Condition K) (hs : ∀ i z, entry X i z ∈ p.val → i < b) :
    perm K h0 h1 b p = p := by
  have eq (Y i z) (he : entry Y i z ∈ p.val) : toggle X b Y i z = z := by
    have hn : ¬ (Y = X ∧ b ≤ i) := by
      rintro ⟨rfl,hi⟩
      exact hi.not_gt (hs _ _ he)
    simp [toggle,hn]
  apply Condition.inj
  ext z
  rw [show perm K h0 h1 b p = action h0 h1 b p from rfl,image]
  constructor
  · rintro ⟨Y,i,u,hu,rfl⟩
    rwa [eq _ _ _ hu]
  · intro hz
    obtain ⟨Y,_,i,u,_,rfl⟩ := item p hz
    exact ⟨_,_,_,hz,by rw [eq _ _ _ hz]⟩

end Idempotent_Ultrafilters.Universe.Collapse.Flip
