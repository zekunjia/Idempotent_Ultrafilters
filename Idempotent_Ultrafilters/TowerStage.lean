module

public import Idempotent_Ultrafilters.TowerStageCode

/-!
# Absolute decoding of stages

The membership track gives a simulation of the enumeration into the
union of any two candidate ordinals. Foundation gives uniqueness at
each shared index, and the domain track says precisely which indices
are shared. For descent, the graph is a subset of an internally small
product once countability of the ordinal has descended.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower.Payload

open ForcingName Bases

variable {M N : Set V} {z r s : Set ℕ} {c d g f : V}

theorem small (a : Payload M z c g r) : SmallSet M c := ⟨g,a.mg,a.func,a.cover⟩

theorem real_bit (a : Payload M z c g r) (i : ℕ) : cell 0 i ∈ z ↔ i ∈ r := by
  rw [a.code,StageCode.tracks]
  simp

theorem domain_bit (a : Payload M z c g r) (i : ℕ) :
    cell 1 i ∈ z ↔ ∃ x ∈ c, ZFSet.pair (nat i) x ∈ g := by
  rw [a.code,StageCode.tracks]
  simp [StageCode.active]

theorem edge_bit (a : Payload M z c g r) (i j : ℕ) :
    cell 2 (cell i j) ∈ z ↔ ∃ x ∈ c, ∃ y ∈ c,
      ZFSet.pair (nat i) x ∈ g ∧ ZFSet.pair (nat j) y ∈ g ∧ x ∈ y := by
  rw [a.code,StageCode.tracks]
  simp only [OfNat.zero_ne_ofNat,false_and,show (1 : ℕ) ≠ 2 by decide,true_and,false_or,StageCode.edges,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨u,v,e,h⟩ => by obtain ⟨rfl,rfl⟩ := cell_injective e; exact h,
    fun h => ⟨i,j,rfl,h⟩⟩

private theorem sim (a : Payload M z c g r) (W : V) :
    CountableCode.Simulation (row z 2) W g := by
  intro i x _ e
  have hx := (ZFSet.pair_mem_prod.mp (a.sub e)).2
  constructor
  · intro j hj
    obtain ⟨y,_,u,_,ey,eu,m⟩ := (a.edge_bit j i).mp hj
    obtain rfl := a.func eu e
    exact ⟨y,m,ey⟩
  · intro y hy
    have m := a.ord.isTransitive.subset_of_mem hx hy
    obtain ⟨j,ey⟩ := a.cover y m
    exact ⟨j,(a.edge_bit j i).mpr ⟨y,m,x,hx,ey,e,hy⟩,ey⟩

private theorem included (a : Payload M z c g r) (b : Payload N z d f s) : g ⊆ f := by
  intro p hp
  obtain ⟨n,hn,x,hx,rfl⟩ := ZFSet.mem_prod.mp (a.sub hp)
  obtain ⟨i,rfl⟩ := mem_omega.mp hn
  obtain ⟨y,hy,ey⟩ := (b.domain_bit i).mp ((a.domain_bit i).mpr ⟨x,hx,hp⟩)
  have eq := (a.sim (c ∪ d)).unique (a.ord.isTransitive.union b.ord.isTransitive)
    (b.sim _) (ZFSet.mem_union.mpr (Or.inl hx)) (ZFSet.mem_union.mpr (Or.inr hy)) hp ey
  rwa [eq]

/-- Uniqueness needs no relation between the models. -/
theorem unique (a : Payload M z c g r) (b : Payload N z d f s) :
    c = d ∧ g = f ∧ r = s := by
  have ab := a.included b
  have ba := b.included a
  refine ⟨ZFSet.ext fun x => ⟨?_,?_⟩,ZFSet.ext fun _ => ⟨fun h => ab h,fun h => ba h⟩,
    Set.ext fun i => (a.real_bit i).symm.trans (b.real_bit i)⟩
  · intro hx
    obtain ⟨i,hi⟩ := a.cover x hx
    exact (ZFSet.pair_mem_prod.mp (b.sub (ab hi))).2
  · intro hx
    obtain ⟨i,hi⟩ := b.cover x hx
    exact (ZFSet.pair_mem_prod.mp (a.sub (ba hi))).2

theorem upward (a : Payload M z c g r) (inc : M ⊆ N) : Payload N z c g r :=
  ⟨inc a.mz,inc a.mc,inc a.mg,inc a.mr,a.ord,a.func,a.sub,a.cover,a.code⟩

/-- It suffices that the particular ordinal being decoded belongs to N. -/
theorem descend_of_mem (a : Payload M z c g r) (h : TransitiveZF M) (hn : TransitiveZF N)
    (inc : N ⊆ M) (same : reals N = reals M) (nc : c ∈ N) : Payload N z c g r := by
  have sc := (small_ordinal_iff hn h inc same nc a.ord).mpr a.small
  have mp : ZFSet.prod ZFSet.omega c ∈ N :=
    ((Term.param hn.infinity).product (Term.param nc) hn).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  have sp : SmallSet N (ZFSet.prod ZFSet.omega c) := by
    apply (SmallSet.omega hn).cross hn sc mp
    intro t ht
    obtain ⟨i,hi,x,hx,e⟩ := ZFSet.mem_prod.mp ht
    exact ⟨i,hi,x,hx,e.symm⟩
  exact ⟨same.symm ▸ a.mz,nc,subset_down h hn inc same mp sp a.mg a.sub,
    same.symm ▸ a.mr,a.ord,a.func,a.sub,a.cover,a.code⟩

theorem descend (a : Payload M z c g r) (h : TransitiveZF M) (hn : TransitiveZF N)
    (inc : N ⊆ M) (same : reals N = reals M)
    (ord : ∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) : Payload N z c g r :=
  a.descend_of_mem h hn inc same ((ord c a.ord).mpr a.mc)

end Idempotent_Ultrafilters.Universe.Tower.Payload
