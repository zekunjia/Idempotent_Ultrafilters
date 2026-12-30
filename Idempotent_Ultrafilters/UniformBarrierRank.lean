module

public import Idempotent_Ultrafilters.Character
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Selecting section ranks for uniform families

A sequence of countable ordinals on a member of a selective ultrafilter
is constant or strictly increasing on a smaller member. In the constant
case the new rank is the successor; in the increasing case it is the
supremum. The same rank works on every infinite further restriction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective.Barrier

open Filter Set Order
open scoped Ordinal

variable {X Y : Set ℕ} {a : ℕ → Ordinal.{0}} {α : Ordinal.{0}} {p : UF}

/-- The two clauses for a positive uniform rank. At a limit the section
ranks must increase strictly, not just have the prescribed supremum. -/
def Ranks (α : Ordinal.{0}) (X : Set ℕ) (a : ℕ → Ordinal.{0}) : Prop :=
  α < ω₁ ∧ ((∃ β, α = succ β ∧ ∀ i ∈ X, a i = β) ∨
    (IsSuccLimit α ∧ StrictMonoOn a X ∧ (∀ i ∈ X, a i < α) ∧
      ∀ β < α, ∃ i ∈ X, β < a i))

theorem Ranks.shrink (h : Ranks α X a) (sub : Y ⊆ X) (hi : Y.Infinite) :
    Ranks α Y a := by
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨β,e,c⟩ | ⟨lim,inc,lt,cof⟩
  · exact Or.inl ⟨β,e,fun i hy => c i (sub hy)⟩
  · refine Or.inr ⟨lim,inc.mono sub,fun i hy => lt i (sub hy),fun β hb => ?_⟩
    obtain ⟨i,hx,le⟩ := cof β hb
    obtain ⟨j,hy,hj⟩ := hi.exists_notMem_finite (finite_Iic i)
    exact ⟨j,hy,le.trans (inc hx (sub hy) (lt_of_not_ge hj))⟩

theorem infinite (hp : Free p) (hx : X ∈ p) : X.Infinite := by
  apply infinite_of_forall_exists_gt
  intro n
  exact Ultrafilter.nonempty_of_mem (inter_mem hx (hp.tail (n+1)))

theorem select_ranks (hp : IsSelective p) (a : ℕ → Ordinal.{0}) (ha : ∀ n, a n < ω₁) :
    ∃ X ∈ p, ∃ α, Ranks α X a := by
  obtain ⟨X,hx,b,hb⟩ := hp.2 (fun i j => a i < a j)
  by_cases h : b
  · have inc : StrictMonoOn a X := fun i hi j hj hij => (hb i hi j hj hij).mpr h
    let α := ⨆ i : X, a i
    have lt (i : ℕ) (hi : i ∈ X) : a i < α := by
      obtain ⟨j,hj,e⟩ := Ultrafilter.nonempty_of_mem (inter_mem hx (hp.1.tail (i+1)))
      exact (inc hi hj e).trans_le (Ordinal.le_iSup (fun t : X => a t) ⟨j,hj⟩)
    have cof (β : Ordinal) (le : β < α) : ∃ i ∈ X, β < a i := by
      obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp le
      exact ⟨i,i.property,hi⟩
    refine ⟨X,hx,α,Ordinal.iSup_lt_omega_one (fun i : X => ha i),Or.inr ⟨?_,inc,lt,cof⟩⟩
    rw [Ordinal.isSuccLimit_iff,isSuccPrelimit_iff_succ_lt]
    obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem hx
    refine ⟨((show 0 ≤ a i from bot_le).trans_lt (lt i hi)).ne',fun β le => ?_⟩
    obtain ⟨j,hj,hlt⟩ := cof β le
    exact (succ_le_of_lt hlt).trans_lt (lt j hj)
  · let m := Function.argminOn a X (Ultrafilter.nonempty_of_mem hx)
    have hm : m ∈ X := Function.argminOn_mem _ _ _
    refine ⟨_,inter_mem hx (hp.1.tail (m+1)),succ (a m),
      (Cardinal.isSuccLimit_omega 1).succ_lt (ha m),Or.inl ⟨a m,rfl,fun i hi => ?_⟩⟩
    exact le_antisymm (le_of_not_gt (fun e => h ((hb m hm i hi.1 hi.2).mp e)))
      (Function.argminOn_le a X hi.1)

end Idempotent_Ultrafilters.Selective.Barrier
