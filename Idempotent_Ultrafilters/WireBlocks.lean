module

public import Idempotent_Ultrafilters.WireRecord
public import Idempotent_Ultrafilters.CollapseStream

/-! # Finite records agree with the stream semantics -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

namespace Machine

variable (L : Machine S X) (p : P)

open Collapse

variable {f : ℕ → V} {n : ℕ} {b c : Collapse.P {X}} {r : V}

theorem make (h : TransitiveZF M) (hf : ∀ i, f i ∈ X) (n : ℕ) :
    L.Runs p (Collapse.decode {X} (block X f hf n)).val
      (Collapse.decode {X} (block X (L.output p f) (L.output_mem p hf) n)).val n
      (S.code (L.state p f n)) := by
  obtain ⟨t,ht,eq⟩ := finite_orbit h (fun i => S.internal h (L.state p f i)) (n+1)
  refine ⟨t,ht,(eq _ _).mpr ⟨Nat.zero_lt_succ _,rfl⟩,?_⟩
  intro i a _ hm
  obtain ⟨_,rfl⟩ := (eq _ _).mp hm
  refine ⟨fun e => by rw [e], fun hi => ⟨f i,hf i,?_,_,L.output_mem p hf i,?_,
    _,S.point (L.state p f (i+1)),?_,(eq _ _).mpr ⟨Nat.succ_lt_succ hi,rfl⟩⟩⟩
  · exact (mem_block hf n i _).mpr ⟨hi,rfl⟩
  · exact (mem_block (L.output_mem p hf) n i _).mpr ⟨hi,rfl⟩
  · exact (L.law _ _ _ _ (hf i) (L.output_mem p hf i)).mpr ⟨rfl,rfl⟩

theorem read (hf : ∀ i, f i ∈ X) (hb : b ∈ stream X f)
    (hr : L.Runs p (Collapse.decode {X} b).val (Collapse.decode {X} c).val n r) :
    S.code (L.state p f n) = r ∧ b ≤ block X f hf n ∧
      c ≤ block X (L.output p f) (L.output_mem p hf) n := by
  obtain ⟨t,_,ht,hr⟩ := hr
  have step (i : ℕ) (hi : i < n)
      (hm : ZFSet.pair (nat i) (S.code (L.state p f i)) ∈ t) :
      ZFSet.pair (nat (i+1)) (S.code (L.state p f (i+1))) ∈ t ∧
      atIndex X (Collapse.decode {X} b).val i (f i) ∧
      atIndex X (Collapse.decode {X} c).val i (L.output p f i) := by
    obtain ⟨x,hx,xb,y,hy,yc,v,hv,hxy,ht'⟩ := (hr i _ (S.point _) hm).2 hi
    have hx' := hb i x xb
    subst x
    obtain ⟨q,rfl⟩ := (S.elements _).mp hv
    obtain ⟨ey,eq⟩ := (L.law _ _ _ _ hx hy).mp hxy
    subst y q
    exact ⟨ht',xb,yc⟩
  have mem (i : ℕ) (hi : i ≤ n) : ZFSet.pair (nat i) (S.code (L.state p f i)) ∈ t := by
    induction i with
    | zero => exact ht
    | succ i ih => exact (step i hi (ih (Nat.le_of_succ_le hi))).1
  exact ⟨(hr n _ (S.point _) (mem n le_rfl)).1 rfl,
    (le_block hf n).mpr fun i hi => (step i hi (mem i hi.le)).2.1,
    (le_block (L.output_mem p hf) n).mpr fun i hi => (step i hi (mem i hi.le)).2.2⟩

end Machine

end Wire

end Idempotent_Ultrafilters.Universe
