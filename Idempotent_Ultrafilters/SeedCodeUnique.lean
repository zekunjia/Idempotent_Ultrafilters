module

public import Idempotent_Ultrafilters.SeedCodeData

/-! # Purity and unambiguous decoding of ordinal-tree codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.SeedCode

open ForcingName

variable {M : Set V} {w t x y : V}

theorem Step.mono {K L : V → V → V → Prop}
    (hs : Step M K w t x) (he : ∀ p r a, K p r a → L p r a) :
    Step M L w t x := by
  rcases hs with e|e|⟨p,hp,q,hq,a,ha,b,hb,A,hA,B,hB,e,d,u,hl,hr⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨p,hp,q,hq,a,ha,b,hb,A,hA,B,hB,e,d,u,he _ _ _ hl,he _ _ _ hr⟩)

theorem step (hs : SeedCode M w t x) : Step M (SeedCode M) w t x := by
  obtain ⟨C,hc,hl,hv⟩ := hs
  obtain ⟨p,_,r,_,a,_,eq,hs⟩ := hv _ hl
  simp only [record,ZFSet.pair_inj] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact hs.mono (fun _ _ _ e => ⟨C,hc,e,hv⟩)

theorem component_lt (x y : V) :
    x.rank < (ZFSet.pair x y).rank ∧ y.rank < (ZFSet.pair x y).rank := by
  have hu : ({x,y} : V) ∈ ZFSet.pair x y := ZFSet.mem_pair.mpr (.inr rfl)
  have hs (a : V) (ha : a ∈ ({x,y} : V)) := (ZFSet.rank_lt_of_mem ha).trans
    (ZFSet.rank_lt_of_mem hu)
  exact ⟨hs _ (ZFSet.mem_pair.mpr (.inl rfl)),hs _ (ZFSet.mem_pair.mpr (.inr rfl))⟩

private theorem descend (p q : V) :
    p.rank < (ZFSet.pair (nat 2) (ZFSet.pair p q)).rank ∧
    q.rank < (ZFSet.pair (nat 2) (ZFSet.pair p q)).rank := by
  have he := (component_lt (nat 2) (ZFSet.pair p q)).2
  exact ⟨(component_lt p q).1.trans he,(component_lt p q).2.trans he⟩

private theorem tag (n : ℕ) : PureSeed (nat n) := by
  apply PureSeed.ord
  induction n with
  | zero => exact ZFSet.isOrdinal_empty
  | succ n ih => exact ZFSet.isOrdinal_succ ih

theorem pure (a : SeedCode M w t x) : PureSeed w := by
  have wf : WellFounded (fun a b : V => a.rank < b.rank) :=
    InvImage.wf ZFSet.rank wellFounded_lt
  induction w using wf.induction generalizing t x with
  | h w ih =>
    rcases a.step with ⟨rfl,ho⟩|⟨rfl,_⟩|⟨p,_,q,_,_,_,_,_,_,_,_,_,rfl,_,_,hl,hr⟩
    · exact .pair (tag 0) (.ord ho)
    · exact .pair (tag 1) (tag 0)
    · exact .pair (tag 2) (.pair (ih _ (descend p q).1 hl) (ih _ (descend p q).2 hr))

theorem determined (a : SeedCode M w t x) (b : SeedCode M w t y) : x = y := by
  have wf : WellFounded (fun a b : V => a.rank < b.rank) :=
    InvImage.wf ZFSet.rank wellFounded_lt
  induction w using wf.induction generalizing t x y with
  | h w ih =>
    rcases a.step with ⟨rfl,_⟩|⟨rfl,rfl,_⟩|⟨p,_,q,_,l,_,r,_,A,_,B,_,rfl,rfl,rfl,hl,hr⟩
    · rcases b.step with ⟨e,_⟩|⟨e,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩
      · exact (ZFSet.pair_inj.mp e).2
      · exact (Nat.zero_ne_one (nat_inj (ZFSet.pair_inj.mp e).1)).elim
      · exact (Nat.zero_ne_add_one _ (nat_inj (ZFSet.pair_inj.mp e).1)).elim
    · rcases b.step with ⟨e,_⟩|⟨_,e,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩
      · exact (Nat.one_ne_zero (nat_inj (ZFSet.pair_inj.mp e).1)).elim
      · exact e.symm
      · exact ((by decide : (1:ℕ) ≠ 2) (nat_inj (ZFSet.pair_inj.mp e).1)).elim
    · rcases b.step with ⟨e,_⟩|⟨e,_⟩|⟨p',_,q',_,l',_,r',_,C,_,D,_,e,et,rfl,hl',hr'⟩
      · exact ((by decide : (2:ℕ) ≠ 0) (nat_inj (ZFSet.pair_inj.mp e).1)).elim
      · exact ((by decide : (2:ℕ) ≠ 1) (nat_inj (ZFSet.pair_inj.mp e).1)).elim
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp (ZFSet.pair_inj.mp e).2
      obtain ⟨rfl,rfl⟩ := zip_inj (real_inj et)
      rw [ih _ (descend p q).1 hl hl',ih _ (descend p q).2 hr hr']

theorem unique (_h : TransitiveZF M) {w t x y : V}
    (_hw : w ∈ M) (_ht : t ∈ M) (_hx : x ∈ M) (_hy : y ∈ M)
    (a : SeedCode M w t x) (b : SeedCode M w t y) : x = y := a.determined b

end Idempotent_Ultrafilters.Universe.SeedCode
