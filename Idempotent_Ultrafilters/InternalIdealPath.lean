module

public import Idempotent_Ultrafilters.InternalIdealMenu
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.UniversePaths

/-! # An internal path of compatible pairs of words

The availability of a positive section is used only to prove external
seriality. The edge predicate stores the current test and two sections
to be preserved. Path absoluteness recovers an internal witness even if
the external choices are not themselves coded in the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary

variable {M : Set V} {T : ℕ → Set ℕ}

structure Stage where
  i : ℕ
  F : Set ℕ
  l : ℕ
  r : ℕ

namespace Stage

noncomputable def code (s : Stage) :=
  ZFSet.pair (nat s.i) (ZFSet.pair (real s.F) (ZFSet.pair (nat s.l) (nat s.r)))

noncomputable def view (x : V) : Stage :=
  ⟨num (leftPart x),asReal (leftPart (rightPart x)),
    num (leftPart (rightPart (rightPart x))),num (rightPart (rightPart (rightPart x)))⟩

theorem view_code (s : Stage) : view s.code = s := by
  simp [view,code]

def Good (s : Stage) := s.l ≠ 0 ∧ s.r ≠ 0 ∧ low s.l = high s.r ∧ s.l ∈ s.F ∧ s.r ∈ s.F

def update (T : ℕ → Set ℕ) (s : Stage) :=
  ((s.F ∩ blockSection s.F s.l) ∩ blockSection s.F s.r) ∩ T (s.i+1)

def Step (T : ℕ → Set ℕ) (s t : Stage) :=
  s.Good ∧ t.i = s.i+1 ∧ t.F = s.update T

theorem step_def (h : TransitiveZF M) (mt : omegaGraph (fun i => real (T i)) ∈ M) :
    Definable M fun v : Env 2 => Step T (view (v 0)) (view (v 1)) := by
  have x := first M 1
  have y := (first M 0).weaken
  have l := ((((x.rightPart h).rightPart h).leftPart h).num h)
  have r := ((((x.rightPart h).rightPart h).rightPart h).num h)
  have n := ((x.leftPart h).num h).succ h
  have f := ((x.rightPart h).leftPart h).toReal h
  have z : Number M (fun _ : Env 2 => 0) := Term.param (nat_mem_model h _)
  have d := (eqNat l z).neg.and ((eqNat r z).neg.and
    ((eqNat (low_number h l) (high_number h r)).and
      ((FilterTest.digit l f).and (FilterTest.digit r f))))
  have g := interReal h (interReal h (interReal h f (block_term h f l))
    (block_term h f r)) (omegaReal h mt n)
  exact d.and ((eqNat ((y.leftPart h).num h) n).and
    (((((y.rightPart h).leftPart h).toReal h).eq g).congr fun _ _ => real_inj.eq_iff))

theorem reflect (h : TransitiveZF M) (dc : DependentChoice M)
    (mt : omegaGraph (fun i => real (T i)) ∈ M) (s : ℕ → Stage)
    (ms : ∀ i, (s i).F ∈ reals M) (st : ∀ i, Step T (s i) (s (i+1))) :
    ∃ t : ℕ → Stage, t 0 = s 0 ∧ (∀ i, Step T (t i) (t (i+1))) ∧
      MapCode M (fun i => (t i).l) ∧ MapCode M (fun i => (t i).r) := by
  obtain ⟨P,mp,ep⟩ := Fusion.bound h h.infinity h.infinity
  obtain ⟨B,mb,eb⟩ := Fusion.bound h (reals_mem h) mp
  obtain ⟨W,mw,ew⟩ := Fusion.bound h h.infinity mb
  have bound (i) : (s i).code ∈ W :=
    ew _ (nat_mem_omega _) _ (eb _ (mem_family.mpr (ms i)) _
      (ep _ (nat_mem_omega _) _ (nat_mem_omega _)))
  obtain ⟨g,mg,g0,_,ge⟩ := internal_path_of_definable h dc mw
    (R := fun x y => Step T (view x) (view y)) (step_def h mt) bound
    (fun i => by simpa only [view_code] using st i)
  have a := ((Diagonal.term h mg ((first M 0).num h)).rightPart h).rightPart h
  refine ⟨fun i => view (g i),?_,ge,omegaGraph_of_term h ((a.leftPart h).num h),
    omegaGraph_of_term h ((a.rightPart h).num h)⟩
  exact (congrArg view g0).trans (view_code _)

end Stage

/-- A sequence of increasing levels with a decreasing mask of all
obligations still passed to later levels. -/
structure Run (M : Set V) (T : ℕ → Set ℕ) (s : ℕ → Stage) : Prop where
  ml : MapCode M (fun i => (s i).l)
  mr : MapCode M (fun i => (s i).r)
  init : (s 0).i = 0 ∧ (s 0).F = T 0
  step : ∀ i, Stage.Step T (s i) (s (i+1))

theorem run_exists (h : TransitiveZF M) (dc : DependentChoice M)
    {J : Mixed.Family} (hj : EndpointIdeal M J) {C : Set ℕ} (mc : C ∈ reals M)
    (ci : C.Infinite) (mt : omegaGraph (fun i => real (T i)) ∈ M)
    (act : ∀ i, Active M J C (T i)) :
    ∃ s, Run M T s := by
  let X := {A : Set ℕ // Active M J C A}
  choose l r valid using fun A : X => A.property.joint h hj mc ci
  let next (i : ℕ) (A : X) : X := ⟨Stage.update T ⟨i,A.val,l A,r A⟩,
    ((A.property.inter (valid A).2.2.2.2.2.1 h hj mc).inter
      (valid A).2.2.2.2.2.2 h hj mc).inter (act _) h hj mc⟩
  let seq : ℕ → X := Nat.rec (motive := fun _ => X) ⟨T 0,act 0⟩ next
  let s (i) : Stage := ⟨i,(seq i).val,l (seq i),r (seq i)⟩
  have st (i) : Stage.Step T (s i) (s (i+1)) := by
    obtain ⟨a,b,c,d,e,_⟩ := valid (seq i)
    exact ⟨⟨a,b,c,d,e⟩,rfl,rfl⟩
  obtain ⟨t,t0,step,ml,mr⟩ := Stage.reflect h dc mt s (fun i => (seq i).property.mem) st
  exact ⟨t,ml,mr,by rw [t0]; exact ⟨rfl,rfl⟩,step⟩

end Idempotent_Ultrafilters.Universe.Arrays
