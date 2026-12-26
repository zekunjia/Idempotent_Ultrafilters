module

public import Idempotent_Ultrafilters.ArrayGeneric
public import Idempotent_Ultrafilters.UniverseAlgebra

/-! # Reading an ultrafilter on the ground-model reals from arrays -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

def vote (R : Words.Family) (G : Set (Reservoir M)) (W : Mask) :=
  ∃ Y ∈ genericFamily G, Occurs R W true Y

def output (R : Words.Family) (G : Set (Reservoir M)) : Mixed.Family :=
  {A ∈ reals M | vote R G (mask A)}

variable {I : Instance} {S : Solution I} {W : Mask} {b : Bool}

theorem bit (h : TransitiveZF M) (c : Coherent R) (g : Generic G)
    (r : R I S) (y : range S.y ∈ genericFamily G) (i : ℕ)
    (e : W = I.test i ∨ W = S.sharp i) :
    vote R G W ↔ S.bit i = true := by
  refine c.support_bit y ?_ ⟨I,S,r,rfl,i,rfl,e⟩
  intro Z hz
  obtain ⟨p,_,eq⟩ := (g.base h).inter y hz
  exact eq ▸ p.inf

theorem Ready.realize (a : Ready R G) (h : TransitiveZF M) (c : Coherent R) (g : Generic G)
    (ha : A ∈ reals M) (hb : B ∈ reals M) (hd : D ∈ reals M) (k : ℕ) :
    ∃ s, k ≤ lo s ∧ (encode s ∈ A ↔ A ∈ output R G) ∧
        (encode s ∈ B ↔ B ∈ output R G) ∧ (encode s ∈ D ↔ D ∈ output R G) := by
  obtain ⟨I,S,r,y,⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := a.sample ha hb hd
  let n := i + j + l + k
  have t {C : Set ℕ} (hc : C ∈ reals M) (m : ℕ) (hm : m ≤ n) (em : I.test m = mask C) :
      encode (S.w n (n+1)) ∈ C ↔ C ∈ output R G := by
    change S.w n (n+1) ∈ mask C ↔ C ∈ reals M ∧ vote R G (mask C)
    rw [and_iff_right hc,← em,S.adjacent hm,bit h c g r y m (.inl rfl)]
  refine ⟨_,?_,t ha i (by unfold n; omega) hi,t hb j (by unfold n; omega) hj,
    t hd l (by unfold n; omega) hl⟩
  rw [(S.ends n (n+1) (Nat.lt_succ_self n)).1]
  exact le_trans (Nat.le_add_left k _) (S.inc.id_le n)

theorem Ready.free (a : Ready R G) (h : TransitiveZF M) (c : Coherent R) (g : Generic G) :
    Mixed.FreeOn (reals M) (output R G) := by
  have e {U V W : Set ℕ} (u : U ∈ reals M) (v : V ∈ reals M) (w : W ∈ reals M) :=
    a.realize h c g u v w
  refine ⟨fun _ ha => ha.1,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,_,u,_⟩ := e (univ_real h) (univ_real h) (univ_real h) 0
    exact u.mp trivial
  · obtain ⟨_,_,u,_⟩ := e (empty_real h) (empty_real h) (empty_real h) 0
    exact fun q => u.mpr q
  · intro X Y x y sub
    obtain ⟨_,_,p,q,_⟩ := e x.1 y y 0
    exact q.mp (sub (p.mpr x))
  · intro X Y x y
    obtain ⟨_,_,p,q,z⟩ := e x.1 y.1 (inter_mem_reals h x.1 y.1) 0
    exact z.mp ⟨p.mpr x,q.mpr y⟩
  · intro X x
    obtain ⟨s,_,p,q,_⟩ := e x (compl_mem_reals h x) x 0
    exact (em (encode s ∈ X)).imp p.mp q.mp
  · intro n u
    obtain ⟨s,l,p,_⟩ := e u.1 u.1 u.1 n
    exact (lt_of_le_of_lt l (lo_lt_encode s)).ne' (p.mpr u)

end Arrays

end Idempotent_Ultrafilters.Universe
