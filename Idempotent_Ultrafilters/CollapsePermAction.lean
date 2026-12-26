module

public import Idempotent_Ultrafilters.CollapseOrder
public import Idempotent_Ultrafilters.LevySymmetry

/-!
# Finite block permutations on numerical collapse coordinates

Every row uses the same involution of the natural numbers. The domain of
rows and the values written at the moved positions are unchanged.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse.Block

open ForcingName Levy

variable {K X y z : V} {i B : ℕ}

noncomputable def entry (X : V) (i : ℕ) (y : V) := ZFSet.pair (ZFSet.pair X (nat i)) y

theorem entry_inj {X' y' : V} {j : ℕ} :
    entry X i y = entry X' j y' ↔ X = X' ∧ i = j ∧ y = y' := by
  simp only [entry,ZFSet.pair_inj,nat_inj.eq_iff,and_assoc]

structure Item where
  row : V
  index : ℕ
  payload : V

instance : Nonempty Item := ⟨⟨∅,0,∅⟩⟩

noncomputable def encode (a : Item) := entry a.row a.index a.payload

private theorem encode_inj : Function.Injective encode := by
  rintro ⟨X,i,y⟩ ⟨X',j,y'⟩ e
  simpa only [encode,entry_inj,Item.mk.injEq] using e

noncomputable def decode := Function.invFun encode

private theorem decode_entry (X : V) (i : ℕ) (y : V) :
    decode (entry X i y) = ⟨X,i,y⟩ :=
  Function.leftInverse_invFun encode_inj ⟨X,i,y⟩

noncomputable def move (B : ℕ) (z : V) :=
  entry (decode z).row (swapBlocks B (decode z).index) (decode z).payload

private theorem move_entry (X : V) (i : ℕ) (y : V) (B : ℕ) :
    move B (entry X i y) = entry X (swapBlocks B i) y := by
  simp only [move,decode_entry]

theorem item (p : Condition K) (hz : z ∈ p.val) :
    ∃ X ∈ K, ∃ i : ℕ, ∃ y ∈ X, entry X i y = z := by
  obtain ⟨X,hX,m,hm,y,hy,e⟩ := p.row z hz
  obtain ⟨i,rfl⟩ := mem_omega.mp hm
  exact ⟨X,hX,i,y,hy,e⟩

noncomputable def moved (B : ℕ) (p : Condition K) :=
  ZFSet.range (fun z : {a : V // a ∈ p.val} => move B z.val)

private theorem mem_moved (B : ℕ) (p : Condition K) (z : V) :
    z ∈ moved B p ↔ ∃ X i y, entry X i y ∈ p.val ∧ entry X (swapBlocks B i) y = z := by
  rw [moved,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨X,_,n,y,_,rfl⟩ := item p ha
    exact ⟨X,n,y,ha,(move_entry _ _ _ _).symm⟩
  · rintro ⟨X,n,y,he,rfl⟩
    exact ⟨⟨_,he⟩,move_entry _ _ _ _⟩

noncomputable def rename (B : ℕ) (p : Condition K) : Condition K where
  val := moved B p
  fin := by
    apply (p.fin.image (move B)).subset
    intro z hz
    obtain ⟨i,e⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,i.property,e⟩
  graph := by
    intro x y z hy hz
    obtain ⟨X,i,u,hu,eu⟩ := (mem_moved _ _ _).mp hy
    obtain ⟨Y,j,v,hv,ev⟩ := (mem_moved _ _ _).mp hz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eu
    obtain ⟨e,rfl⟩ := ZFSet.pair_inj.mp ev
    obtain ⟨rfl,ee⟩ := ZFSet.pair_inj.mp e
    obtain rfl := (swapBlocks_involutive B).injective (nat_inj ee)
    exact p.graph hu hv
  row := by
    intro z hz
    obtain ⟨X,i,u,hu,rfl⟩ := (mem_moved _ _ _).mp hz
    obtain ⟨Y,hY,j,v,hv,e⟩ := item p hu
    obtain ⟨rfl,rfl,rfl⟩ := entry_inj.mp e
    exact ⟨_,hY,_,nat_mem_omega _,_,hv,rfl⟩

theorem mem_rename (B : ℕ) (p : Condition K) (z : V) :
    z ∈ (rename B p).val ↔ ∃ X i y, entry X i y ∈ p.val ∧ entry X (swapBlocks B i) y = z :=
  mem_moved B p z

theorem involutive (B : ℕ) : Function.Involutive (rename (K := K) B) := by
  intro p
  apply Condition.inj
  ext z
  rw [mem_rename]
  constructor
  · rintro ⟨X,i,y,he,rfl⟩
    obtain ⟨Y,j,u,hu,eq⟩ := (mem_rename _ _ _).mp he
    obtain ⟨rfl,rfl,rfl⟩ := entry_inj.mp eq
    rwa [swapBlocks_involutive B j]
  · intro hz
    obtain ⟨X,_,i,y,_,rfl⟩ := item p hz
    exact ⟨X,swapBlocks B i,y,(mem_rename _ _ _).mpr ⟨X,i,y,hz,rfl⟩,
      by rw [swapBlocks_involutive B i]⟩

theorem monotone (B : ℕ) : Monotone (rename (K := K) B) := by
  intro p q hpq z hz
  obtain ⟨X,i,y,he,e⟩ := (mem_rename _ _ _).mp hz
  exact (mem_rename _ _ _).mpr ⟨X,i,y,hpq he,e⟩

noncomputable def perm (K : V) (B : ℕ) : Condition K ≃o Condition K where
  toFun := rename B
  invFun := rename B
  left_inv := involutive B
  right_inv := involutive B
  map_rel_iff' := by
    intro p q
    change rename B p ≤ rename B q ↔ p ≤ q
    refine ⟨fun he => ?_,fun he => monotone B he⟩
    have hm := monotone B he
    rwa [involutive B p,involutive B q] at hm

theorem bound (p : Condition K) : ∃ b : ℕ, ∀ X i y, entry X i y ∈ p.val → i < b := by
  obtain ⟨m,hm⟩ := (p.fin.image (fun z => (decode z).index)).bddAbove
  refine ⟨m+1,fun X i y he => Nat.lt_succ_of_le ?_⟩
  simpa only [decode_entry] using hm (Set.mem_image_of_mem _ he)

theorem merge (p q : Condition K)
    (hd : ∀ x y z, ZFSet.pair x y ∈ p.val → ZFSet.pair x z ∉ q.val) :
    ∃ r, r ≤ p ∧ r ≤ q := by
  let r : Condition K :=
    { val := p.val ∪ q.val
      fin := (p.fin.union q.fin).subset fun _ e => ZFSet.mem_union.mp e
      graph := by
        intro x y z hy hz
        rcases ZFSet.mem_union.mp hy with ey|ey <;>
          rcases ZFSet.mem_union.mp hz with ez|ez
        · exact p.graph ey ez
        · exact (hd _ _ _ ey ez).elim
        · exact (hd _ _ _ ez ey).elim
        · exact q.graph ey ez
      row := fun z hz => (ZFSet.mem_union.mp hz).elim (p.row z) (q.row z) }
  exact ⟨r,fun _ he => ZFSet.mem_union.mpr (.inl he),fun _ he => ZFSet.mem_union.mpr (.inr he)⟩

theorem compatible (p q : Condition K) : ∃ B, ∃ r, r ≤ perm K B p ∧ r ≤ q := by
  obtain ⟨m,hm⟩ := bound p
  obtain ⟨n,hn⟩ := bound q
  let B := max m n
  refine ⟨B,merge (rename B p) q ?_⟩
  intro x y z hy hz
  obtain ⟨X,i,a,ha,e⟩ := (mem_rename _ _ _).mp hy
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
  have hi : i < B := (hm X i a ha).trans_le (le_max_left _ _)
  have hj : swapBlocks B i < B := (hn X (swapBlocks B i) z hz).trans_le (le_max_right _ _)
  simp only [swapBlocks,hi,↓reduceIte] at hj
  exact hj.not_ge (Nat.le_add_left _ _)

end Idempotent_Ultrafilters.Universe.Collapse.Block
