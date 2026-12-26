module

public import Idempotent_Ultrafilters.SampleMenuPresentation
public import Idempotent_Ultrafilters.RelAnalyticObstruction
public import Idempotent_Ultrafilters.PinnedPair

/-!
# Obstruction to dense pairs of sound menu readings

Only opposite signs need to be presented by an analytic relation. Equal
signs give genuine negative cylinders directly by the ideal laws.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Menu

open ForcingName Rel
open scoped symmDiff Classical

variable {W : Set V} {J : Mixed.Family} {D : Set ℕ}

theorem obstruction (d : Menu) (h : TransitiveZF W) (hc : InternalChoice W)
    (hm : W.Countable) (hi : d.Indexed W) (hj : EndpointIdeal W J)
    (hd : D ∈ reals W) (di : D.Infinite)
    (sound : ∀ s, MapCode W s → d.Valid s → ∀ Y ∈ reals W, Y.Infinite →
      d.Tail s Y → SignedCylinder J (d.maskSet s) Y (Decidable.decide (d.sign s)))
    (dense : ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ D → X.Infinite →
      ∃ Y ∈ reals W, Y ⊆ X ∧ Y.Infinite ∧ ∃ s t, MapCode W s ∧ MapCode W t ∧
        d.Valid s ∧ d.Valid t ∧ A = d.maskSet s ∆ d.maskSet t ∧ d.Tail s Y ∧ d.Tail t Y) : False := by
  obtain ⟨P,defP,clP,eP⟩ := presentation h hi
  have xor (s t : ℕ → ℕ) (ms : MapCode W s) (mt : MapCode W t) (vs : d.Valid s) (vt : d.Valid t)
      (Y) (my : Y ∈ reals W) (yi : Y.Infinite) (ys : d.Tail s Y) (yt : d.Tail t Y) :=
    (sound s ms vs Y my yi ys).xor (sound t mt vt Y my yi yt) h hj
      (maskSet_mem h hi ms) (maskSet_mem h hi mt) my
  apply no_analytic_witness h hm hc hj hd di defP clP
  · intro A ma Y my yi e
    obtain ⟨s,t,ms,mt,vs,vt,rfl,ne,ys,yt⟩ := (eP A ma Y my).mp e
    have eq := xor s t ms mt vs vt Y my yi ys yt
    have dn : Decidable.decide (d.sign s) ≠ Decidable.decide (d.sign t) :=
      fun he => ne (propext (decide_eq_decide.mp he))
    rw [Bool.eq_not.mpr dn,Bool.not_xor_self] at eq
    exact eq
  · intro A ma X mx sub xi
    obtain ⟨Y,my,yx,yi,s,t,ms,mt,vs,vt,ea,ys,yt⟩ := dense A ma X mx sub xi
    refine ⟨Y,my,yx,yi,?_⟩
    by_cases e : d.sign s = d.sign t
    · have eq := xor s t ms mt vs vt Y my yi ys yt
      rw [e,Bool.xor_self] at eq
      exact .inr (ea.symm ▸ eq)
    · exact .inl ((eP A ma Y my).mpr ⟨s,t,ms,mt,vs,vt,ea,e,ys,yt⟩)

end Idempotent_Ultrafilters.Universe.Sample.Menu
