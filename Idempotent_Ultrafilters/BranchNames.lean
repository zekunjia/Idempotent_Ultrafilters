module

public import Idempotent_Ultrafilters.ReservoirFusion

/-! # Reading branch names on a selective reservoir -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter

structure Stem (p : Ultrafilter ℕ) where
  s : Finset ℕ
  H : Set ℕ
  large : H ∈ p

variable {p : Ultrafilter ℕ}

def Stem.Extends (q r : Stem p) :=
  r.s ⊆ q.s ∧ q.H ⊆ r.H ∧
    ∀ j ∈ q.s, j ∉ r.s → j ∈ r.H ∧ ∀ i ∈ r.s, i < j

def Stem.Matches (q : Stem p) (X : Set ℕ) := Follows X q.s q.H

theorem Stem.compatible {q r : Stem p} {X : Set ℕ}
    (hq : q.Matches X) (hr : r.Matches X) :
    ∃ t : Stem p, t.Extends q ∧ t.Extends r ∧ t.Matches X := by
  let t : Stem p := ⟨q.s ∪ r.s, q.H ∩ r.H, inter_mem q.large r.large⟩
  have hs : (↑t.s : Set ℕ) ⊆ X := by
    rw [show t.s = q.s ∪ r.s from rfl, Finset.coe_union]
    exact union_subset hq.1 hr.1
  refine ⟨t,⟨Finset.subset_union_left,inter_subset_left,fun j hj => hq.2 j (hs hj)⟩,
    ⟨Finset.subset_union_right,inter_subset_right,fun j hj => hr.2 j (hs hj)⟩,hs,?_⟩
  intro j hj hn
  have h₁ := hq.2 j hj (fun h => hn (Finset.mem_union_left _ h))
  have h₂ := hr.2 j hj (fun h => hn (Finset.mem_union_right _ h))
  exact ⟨⟨h₁.1,h₂.1⟩,fun i hi => (Finset.mem_union.mp hi).elim (h₁.2 i) (h₂.2 i)⟩

/-- A finite decision covers the first n labels, is stable when compatible,
and witnesses the n-th test of the tree. -/
structure BranchName (p : Ultrafilter ℕ) (α : Type) (q : Stem p)
    (T : Set ℕ → (n : ℕ) → (Fin n → α) → Prop) where
  decides : ∀ n, Stem p → (Fin n → α) → Prop
  valid : ∀ n c u, decides n c u → ∀ X, c.Matches X → T X n u
  compatible : ∀ n m c d u w, decides n c u → decides m d w →
    ∀ t : Stem p, t.Extends c → t.Extends d →
    ∀ i : ℕ, ∀ a : i < n, ∀ b : i < m, u ⟨i,a⟩ = w ⟨i,b⟩
  dense : ∀ n, Dense p (fun s H => ∃ h : H ∈ p, (∃ u, decides n ⟨s,H,h⟩ u) ∨
    ¬ ∃ t : Stem p, t.Extends ⟨s,H,h⟩ ∧ t.Extends q)

theorem BranchName.branch {α : Type} {q : Stem p}
    {T : Set ℕ → (n : ℕ) → (Fin n → α) → Prop} (b : BranchName p α q T)
    (hp : IsSelective p) :
    ∃ X ∈ p, q.Matches X ∧ ∃ f : ℕ → α, ∀ n, T X n (fun i => f i.val) := by
  obtain ⟨X,hX,hq,hits⟩ := meet_countably hp _ b.dense q.s q.H q.large
  have choose_step (n) : ∃ (c : Stem p) (u : Fin n → α), c.Matches X ∧ b.decides n c u := by
    obtain ⟨s,H,hH,⟨hH',h⟩,hm⟩ := hits n
    let c : Stem p := ⟨s,H,hH⟩
    obtain ⟨t,ht,ht',_⟩ := Stem.compatible (q := c) (r := q) hm hq
    obtain ⟨u,hu⟩ := h.resolve_right (fun he => he ⟨t,ht,ht'⟩)
    exact ⟨c,u,hm,hu⟩
  choose c u hc hu using choose_step
  let f := fun i => u (i+1) ⟨i,Nat.lt_succ_self i⟩
  refine ⟨X,hX,hq,f,fun n => ?_⟩
  have e : (fun i : Fin n => f i.val) = u n := by
    funext i
    obtain ⟨t,ht,ht',_⟩ := Stem.compatible (hc (i.val+1)) (hc n)
    exact b.compatible _ _ _ _ _ _ (hu _) (hu _) t ht ht' i.val (Nat.lt_succ_self _) i.isLt
  rw [e]
  exact b.valid n _ _ (hu n) X (hc n)

end Idempotent_Ultrafilters.Selective
