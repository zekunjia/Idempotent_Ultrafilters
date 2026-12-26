module

public import Idempotent_Ultrafilters.MixedDomainReflect
public import Idempotent_Ultrafilters.FragmentChoiceSentences
public import Idempotent_Ultrafilters.FragmentStep

/-! # Recognizing mixed definitions by an internal satisfaction test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set RelativeL

variable {M : Set V} {x y b : V}

open MixedDomain

def PresentsLayer (M : Set V) (w D Y : V) :=
  ∀ z ∈ M, z ∈ Y ↔ z ∈ insert w (insert D D) ∨ z ⊆ ZFSet.omega

def Reports (M : Set V) (w x : V) :=
  ∃ D ∈ M, SmallSet M D ∧ D.IsTransitive ∧ ZFSet.omega ⊆ D ∧
    ∃ Y ∈ M, PresentsLayer M w D Y ∧ x ∈ step Y

variable {w D Y : V}

theorem layer_iff (h : TransitiveZF M) (mw : w ∈ M) (md : D ∈ M) (my : Y ∈ M) :
    PresentsLayer M w D Y ↔ Y = layer M w D := by
  have eq (z : V) (mz : z ∈ M) : z ∈ layer M w D ↔
      z ∈ insert w (insert D D) ∨ z ⊆ ZFSet.omega := by
    rw [layer,ZFSet.mem_union,mem_internal_power,and_iff_right mz]
  exact ⟨fun p => h.extensionality my (layer_mem h mw md) fun z mz =>
    (p z mz).trans (eq z mz).symm, by rintro rfl; exact eq⟩

theorem reports_iff (h : TransitiveZF M) (mw : w ∈ M) :
    Reports M w x ↔ Described M w x := by
  constructor
  · rintro ⟨D,md,s,t,p,Y,my,m,e⟩
    obtain rfl := (layer_iff h mw md my).mp m
    exact ⟨D,md,s,t,fun i => p (nat_mem_omega i),mem_step.mp e⟩
  · rintro ⟨D,md,s,t,p,e⟩
    have my := layer_mem h mw md
    refine ⟨D,md,s,t,?_,_,my,(layer_iff h mw md my).mpr rfl,mem_step.mpr e⟩
    intro z mz
    obtain ⟨i,rfl⟩ := mem_omega.mp mz
    exact p i

variable {n : ℕ} {u d y t : Env n → V}

theorem presentsLayer (a : Expr u) (b : Expr d) (c : Expr y) :
    Test fun M v => PresentsLayer M (u v) (d v) (y v) := by
  unfold PresentsLayer
  apply allValue
  exact ((top n).mem c.weaken).iff (((top n).mem (a.insert (b.insert b)).weaken).or
    ((top n).sub Expr.omega))

theorem reports (a : Expr u) (b : Expr t) : Test fun M v => Reports M (u v) (t v) := by
  unfold Reports
  apply exValue
  apply (small (top n)).and
  apply (top n).transitive.and
  apply (Expr.omega.sub (top n)).and
  apply exValue
  exact (presentsLayer a.weaken.weaken (top n).weaken (top (n+1))).and
    (step_test (top (n+1)) b.weaken.weaken)

end Idempotent_Ultrafilters.Universe.Fragment
