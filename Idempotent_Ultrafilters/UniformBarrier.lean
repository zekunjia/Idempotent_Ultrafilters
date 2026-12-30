module

public import Idempotent_Ultrafilters.UniformBarrierLimit
public import Idempotent_Ultrafilters.TukeyBelow

/-!
# Uniform barriers below a selective ultrafilter

For every free ultrafilter Tukey below a selective p we obtain a uniform
barrier on a member of p. Its induced ultrafilter is Rudin–Keisler
equivalent to the given ultrafilter: the forward map is injective and
a left inverse witnesses the reverse reduction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Ordinal Classical

variable {p v : UF} {X : Set ℕ} {B : Barrier.Family} {α : Ordinal.{0}}

/-- The filter generated on the barrier by its restrictions to members
of p. This description does not depend on any choice of labels. -/
def InducedOn (p : UF) (X : Set ℕ) (B : Barrier.Family) (w : Ultrafilter B) : Prop :=
  ∀ D : Set B, D ∈ w ↔ ∃ H ∈ p, H ⊆ X ∧ ∀ s : B, (s.val : Set ℕ) ⊆ H → s ∈ D

namespace Barrier

variable {f : Finset ℕ → ℕ}

theorem Code.positive (c : Code p v α X B f) (hv : Free v) : 0 < α := by
  have ne : ∅ ∉ B := by
    intro h
    obtain ⟨H,_,d⟩ := c.covers _ (Ultrafilter.compl_mem_iff_notMem.mpr (hv (f ∅)))
    exact d _ h (by simp) rfl
  have u := c.uniform
  cases u with
  | zero => exact (ne rfl).elim
  | node _ _ r _ =>
    rcases r.2 with ⟨β,rfl,_⟩|⟨lim,_⟩
    · exact (show 0 ≤ β from bot_le).trans_lt (Order.lt_succ β)
    · exact lt_of_le_of_ne bot_le (Ordinal.isSuccLimit_iff.mp lim).1.symm

private theorem Code.meets (c : Code p v α X B f) (hp : Free p)
    {H : Set ℕ} (hh : H ∈ p) : (restrictTo B H).Nonempty := by
  obtain ⟨s,hs,sub,_⟩ := c.uniform.initial inter_subset_left
    (infinite hp (inter_mem c.large hh))
  exact ⟨s,hs,sub.trans inter_subset_right⟩

/-- The label set is large exactly when it contains the labels of a
whole restriction of the uniform family. -/
theorem Code.test (c : Code p v α X B f) (hp : Free p) (A : Set ℕ) :
    A ∈ v ↔ ∃ H ∈ p, H ⊆ X ∧ ∀ s ∈ B, (s : Set ℕ) ⊆ H → f s ∈ A := by
  constructor
  · intro ha
    obtain ⟨H,hh,d⟩ := c.covers A ha
    exact ⟨_,inter_mem hh c.large,inter_subset_right,
      fun s hs sub => d s hs (sub.trans inter_subset_left)⟩
  · rintro ⟨H,hh,_,d⟩
    by_contra hn
    obtain ⟨K,hk,e⟩ := c.covers _ (Ultrafilter.compl_mem_iff_notMem.mpr hn)
    obtain ⟨s,hs,sub⟩ := c.meets hp (inter_mem hh hk)
    exact e s hs (sub.trans inter_subset_right) (d s hs (sub.trans inter_subset_left))

/-- Thin to the inclusion-minimal members. A restriction cannot consist
entirely of nonminimal members: one of its nodes has smallest size. -/
theorem Code.barrier (c : Code p v α X B f) (hp : Free p) (hv : Free v) :
    ∃ Y C, UniformBarrier α Y C ∧ Code p v α Y C f := by
  let good := {t ∈ B | ∀ s ∈ B, s ⊆ t → s = t}
  have large : f '' good ∈ v := by
    by_contra hn
    obtain ⟨H,hh,d⟩ := c.covers _ (Ultrafilter.compl_mem_iff_notMem.mpr hn)
    let t := Function.argminOn Finset.card (restrictTo B H) (c.meets hp hh)
    have ht : t ∈ restrictTo B H := Function.argminOn_mem _ _ _
    apply d _ ht.1 ht.2
    refine ⟨t,⟨ht.1,fun s hs sub => ?_⟩,rfl⟩
    have es : s ∈ restrictTo B H := ⟨hs,fun _ hx => ht.2 (sub hx)⟩
    exact Finset.eq_of_subset_of_card_le sub (Function.argminOn_le _ _ es)
  obtain ⟨Y,hy,sub,d⟩ := (c.test hp _).mp large
  have hi := infinite hp hy
  have u := c.uniform.shrink sub hi
  refine ⟨Y,restrictTo B Y,⟨hi,c.positive hv,u.small,u,u.inside,
    fun _ he i => u.initial he i,?_⟩,hy,u,c.inj.mono (fun _ e => e.1),?_⟩
  · intro s hs t ht st
    obtain ⟨a,ha,eq⟩ := d t ht.1 ht.2
    have e := c.inj ha.1 ht.1 eq
    subst a
    exact ha.2 s hs.1 st
  · intro A ha
    obtain ⟨H,hh,d⟩ := c.covers A ha
    exact ⟨H,hh,fun s hs => d s hs.1⟩

theorem Code.equivalence (c : Code p v α X B f) (hp : Free p) :
    ∃ w : Ultrafilter B, InducedOn p X B w ∧ ∃ (e : B → ℕ) (g : ℕ → B),
      Function.LeftInverse g e ∧ w.map e = v ∧ v.map g = w := by
  let e : B → ℕ := fun s => f s.val
  have inj : Function.Injective e := fun s t eq => Subtype.ext (c.inj s.property t.property eq)
  obtain ⟨s,hs,_⟩ := c.meets hp c.large
  let _ : Nonempty B := ⟨⟨s,hs⟩⟩
  obtain ⟨g,left⟩ := inj.hasLeftInverse
  refine ⟨v.map g,?_,e,g,left,?_,rfl⟩
  · intro D
    rw [Ultrafilter.mem_map,c.test hp]
    refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro d t sub
      have ht : g (e t) ∈ D := d _ t.property sub
      rwa [left] at ht
    · intro d t ht sub
      let u : B := ⟨t,ht⟩
      change g (e u) ∈ D
      rw [left]
      exact d u sub
  · apply Ultrafilter.ext
    intro A
    rw [Ultrafilter.mem_map,Ultrafilter.mem_map,c.test hp,c.test hp A]
    refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun t => forall_congr' fun ht => forall_congr' fun _ => ?_
    let u : B := ⟨t,ht⟩
    change e (g (e u)) ∈ A ↔ e u ∈ A
    rw [left]

end Barrier

/-- Uniform barrier representation with explicit maps in both directions.
The barrier meets every infinite subset of X in an initial segment and
has no two distinct members comparable by inclusion. -/
theorem TukeyBelow.uniform_barrier (ht : TukeyBelow v p) (hp : IsSelective p) (hv : Free v) :
    ∃ X ∈ p, ∃ (α : Ordinal.{0}) (B : Barrier.Family), UniformBarrier α X B ∧
      ∃ w : Ultrafilter B, InducedOn p X B w ∧ ∃ (e : B → ℕ) (g : ℕ → B),
        Function.LeftInverse g e ∧ w.map e = v ∧ v.map g = w := by
  obtain ⟨α,_,_,_,c⟩ := Barrier.of_generated hp (ht.generated hp)
  obtain ⟨Y,C,hb,d⟩ := c.barrier hp.1 hv
  exact ⟨Y,d.large,α,C,hb,d.equivalence hp.1⟩

end Idempotent_Ultrafilters.Selective
