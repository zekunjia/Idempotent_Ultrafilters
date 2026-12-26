module

public import Idempotent_Ultrafilters.RelFrontCompact
public import Idempotent_Ultrafilters.RelComputedCode
public import Idempotent_Ultrafilters.RelFamily
public import Idempotent_Ultrafilters.PureCapture

/-!
# Separating positive and negative tests above a finite stem

A good stem admits a computed monotone separator. No soundness claim
is imposed on points where no continuation of the stem certifies either
side. At a certified stem one finite-window test already suffices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Front

open ForcingName Set

variable {M : Set V} {p u : Mixed.Family} {c : V} {s : Set ℕ}

def Separates (M : Set V) (p : Mixed.Family) (c : V) (s : Set ℕ) (u : Mixed.Family) :=
  ∀ X ∈ reals M, ∀ Y ∈ reals M, Y ∈ p →
    Cube c X (s ∪ Y) → X ∈ u ∧ Xᶜ ∉ u

def Good (M : Set V) (p : Mixed.Family) (c : V) (s : Set ℕ) :=
  ∃ u, Computed M p u ∧ Separates M p c s u

theorem separates_def (h : TransitiveZF M) (wp : family p ∈ M) (wc : c ∈ M)
    {k : ℕ} {a : Env k → Set ℕ} {b : Env k → V} (ha : RealTerm M a) (hb : Term M b) :
    Definable M fun v => Separates M p c (a v) (FilterTest.members (b v)) := by
  unfold Separates
  apply FilterTest.forallReal h
  apply FilterTest.forallReal h
  have x := ((first M k).toReal h).weaken
  have y := (first M (k+1)).toReal h
  have z := hb.weaken.weaken
  exact ((y.mem (Term.param wp)).congr fun _ _ => mem_family).imp
    ((cube_def h (Term.param wc) x (Ramp.join h ha.weaken.weaken y)).imp
      ((x.mem z).and ((Cube.complement_term h x).mem z).neg))

theorem good_def (h : TransitiveZF M) (wp : family p ∈ M) (wc : c ∈ M)
    {k : ℕ} {a : Env k → Set ℕ} (ha : RealTerm M a) :
    Definable M fun v => Good M p c (a v) := by
  obtain ⟨E,he,ee⟩ := computed_set h wp
  have hd : Definable M fun v =>
      ∃ u ∈ E, Separates M p c (a v) (FilterTest.members u) := by
    apply Tower.bex h (Term.param he)
    exact separates_def h wp wc ha.weaken (first M k)
  apply hd.congr
  intro v _
  constructor
  · rintro ⟨b,hb,hs⟩
    obtain ⟨u,rfl,hu⟩ := (ee _).mp hb
    exact ⟨u,hu,by rwa [FilterTest.members_family] at hs⟩
  · rintro ⟨u,hu,hs⟩
    exact ⟨_,(ee _).mpr ⟨u,rfl,hu⟩,by rwa [FilterTest.members_family]⟩

theorem next_term (h : TransitiveZF M) (wp : family p ∈ M) (wc : c ∈ M)
    {k : ℕ} {a : Env k → Set ℕ} (ha : RealTerm M a) :
    RealTerm M (fun v => {i | Good M p c (insert i (a v))}) :=
  realAbstraction h (fun v i => Good M p c (insert i (a v)))
    (good_def h wp wc (Galvin.insert_term h ((first M k).num h) ha.weaken))

theorem Certified.good (e : Certified M c s) (h : TransitiveZF M) (wc : c ∈ M)
    (hs : s.Finite) : Good M p c s := by
  obtain ⟨k,hk⟩ := e
  let u := {X ∈ reals M | Cube c (X ∪ Ici k) s}
  have ht : family u ∈ M := by
    apply byRule h
    have t : RealTerm M (fun _ : Env 1 => Ici k) := Term.param (tail_mem_reals h k)
    exact cube_def h (Term.param wc) (Ramp.join h ((first M 0).toReal h) t)
      (Term.param (Two.finite_real h hs))
  refine ⟨u,Computed.leaf ht ⟨k,?_⟩ ?_,?_⟩
  · intro X hx Y hy he
    have eq : X ∪ Ici k = Y ∪ Ici k := by
      ext i
      by_cases hi : i < k
      · simp [hi.not_ge,he i hi]
      · simp [le_of_not_gt hi]
    exact and_congr (iff_of_true hx hy) (by rw [eq])
  · intro X _ Y hy sub e
    exact ⟨hy,e.2.mono (union_subset_union_left _ sub) Subset.rfl⟩
  · intro X hx Y _ _ hx'
    have hX := hx'.mono (subset_union_left (t := Ici k)) subset_union_left
    exact ⟨⟨hx,hX⟩,fun he => hk X hx hX he.2⟩

end Idempotent_Ultrafilters.Universe.Rel.Front
