module

public import Idempotent_Ultrafilters.TowerClub
public import Idempotent_Ultrafilters.TowerLadder
public import Idempotent_Ultrafilters.StrongEquivalence
public import Idempotent_Ultrafilters.StrongDescent

/-!
# Bounds for reflecting regular strong limits

On limit ordinals, failure of a short cofinal map gives strict bounds
even for partial functions. Below a regular strong limit a single
internal function can simultaneously move a stage into a prescribed
club and give enough indices there to cover its internal power set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Tower

variable {M : Set V} {K C a : V}

theorem StrongLimit.nonzeroLimit (e : StrongLimit M K) (h : TransitiveZF M) :
    NonzeroLimit K :=
  ⟨fun eq => ZFSet.notMem_empty _ (eq ▸ e.infinite),fun _ ha => e.larger h ha⟩

theorem StrongLimit.not_short (e : StrongLimit M K) : ¬ Short M K := by
  rintro ⟨d,hd,l,ml,fn,cof⟩
  obtain ⟨b,hb,bd⟩ := e.regular _ hd _ ml fn
  obtain ⟨j,hj,u,hu,p,lt⟩ := cof b hb
  exact ZFSet.mem_asymm lt (bd _ hj _ hu p)

namespace Tower

/-- At a limit stage a non-strict bound can be turned into a strict
one by applying the non-cofinality hypothesis above a later point. -/
theorem strongLimit_of_closure (ma : a ∈ M) (oa : a.IsOrdinal) (inf : ZFSet.omega ∈ a)
    (lim : NonzeroLimit a) (reg : ¬ Short M a)
    (power : ∀ b ∈ a, BelowSize M a (internalPower M b)) : StrongLimit M a := by
  refine ⟨ma,oa,inf,?_,?_⟩
  · intro d hd F mf fn
    by_contra fail
    apply reg
    refine ⟨d,hd,F,mf,fn,fun t ht => ?_⟩
    obtain ⟨b,hb,lt⟩ := lim.2 t ht
    by_contra miss
    apply fail
    refine ⟨b,hb,fun j hj u hu p => ?_⟩
    by_contra bad
    have sub := ((oa.mem hu).notMem_iff_subset (oa.mem hb)).mp bad
    exact miss ⟨j,hj,u,hu,p,sub lt⟩
  · intro b hb X _ hx
    have eq : X = internalPower M b := ZFSet.ext fun x => (hx x).trans mem_internalPower.symm
    rw [eq]
    exact power b hb

private def Bounds (M : Set V) (C i y : V) :=
  y ∈ C ∧ i ∈ y ∧ ∃ g ∈ M, StrongLimit.Enumerates y (internalPower M i) g

private theorem bounds_def (h : TransitiveZF M) (mc : C ∈ M) :
    Definable M fun v : Env 2 => Bounds M C (v 1) (v 0) := by
  have i := (first M 0).weaken
  have y := first M 1
  apply (y.mem (Term.param mc)).and
  apply (i.mem y).and
  apply Hierarchy.exValue
  exact StrongLimit.enumerates_def h y.weaken (i.internalPower h).weaken (first M 2)

private theorem bounds_exist (e : StrongLimit M K) (h : TransitiveZF M)
    (c : Club K C) {i : V} (hi : i ∈ K) : ∃ y ∈ M, Bounds M C i y := by
  obtain ⟨d,hd,g,mg,fn,cover⟩ := e.strong i hi _ (internalPower_mem h (h.transitive e.mem hi))
    (fun _ => mem_internalPower)
  have both : ∃ y ∈ C, i ∈ y ∧ d ⊆ y := by
    rcases (e.ordinal.mem hi).subset_total (e.ordinal.mem hd) with id | di
    · obtain ⟨y,hy,dy⟩ := c.cofinal d hd
      have oy := e.ordinal.mem (c.subset hy)
      exact ⟨y,hy,(e.ordinal.mem hi).mem_of_subset_of_mem oy id dy,oy.subset_of_mem dy⟩
    · obtain ⟨y,hy,iy⟩ := c.cofinal i hi
      exact ⟨y,hy,iy,fun _ p => (e.ordinal.mem (c.subset hy)).mem_trans (di p) iy⟩
  obtain ⟨y,hy,iy,sub⟩ := both
  refine ⟨y,h.transitive e.mem (c.subset hy),hy,iy,g,mg,fn,?_⟩
  intro x hx
  obtain ⟨j,hj,p⟩ := cover x hx
  exact ⟨_,sub hj,p⟩

/-- Choose a club point above each index that bounds a cover of its
power set. The covering graphs themselves need not be chosen uniformly. -/
theorem power_bounds (e : StrongLimit M K) (h : TransitiveZF M) (hc : InternalChoice M)
    (mc : C ∈ M) (c : Club K C) :
    ∃ F ∈ M, Functional F ∧ ∀ i ∈ K, applyGraph F i ∈ C ∧ i ∈ applyGraph F i ∧
      ∃ g ∈ M, StrongLimit.Enumerates (applyGraph F i) (internalPower M i) g := by
  obtain ⟨f,term,sel⟩ := hc.select_definable h e.mem (P := Bounds M C)
    (bounds_def h mc) (fun _ hi => bounds_exist e h c hi)
  obtain ⟨F,mf,fn,edge⟩ := term.graph h e.mem
  refine ⟨F,mf,fn,fun i hi => ?_⟩
  rw [fn.apply_eq (edge i hi)]
  exact sel i hi

end Tower

namespace InaccessibleCut

variable {D D' : Set V}

/-- Closure under ambient functions passes through nested cuts. -/
theorem trans (e : InaccessibleCut M D K) (s : InaccessibleCut D D' a) :
    InaccessibleCut M D' a := by
  obtain ⟨d,md,ed⟩ := s.internal
  refine ⟨s.core,s.part.trans e.part,⟨_,e.part md,ed⟩,e.part s.height,
    s.ordinal,s.ordinals,?_⟩
  intro X hx f mf fn g
  apply s.closed X hx f _ fn g
  apply e.closed X (s.part hx) f mf fn
  intro z hz
  obtain ⟨x,mx,y,my,p⟩ := g z hz
  exact ⟨_,mx,_,s.part my,p⟩

/-- A reflected regular strong limit gives a cut simultaneously in the
ambient universe and in its prescribed larger cut. -/
theorem subcut (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    (ha : a ∈ K) (s : StrongLimit M a) :
    ∃ D', InaccessibleCut M D' a ∧ InaccessibleCut D D' a := by
  have d := e.core_choice h hc
  have inner := s.descend h e.core e.part ((e.ordinals _).mp ha).1 d
  obtain ⟨A,cut⟩ := inner.cut e.core d
  exact ⟨A,e.trans cut,cut⟩

end InaccessibleCut

end Idempotent_Ultrafilters.Universe
