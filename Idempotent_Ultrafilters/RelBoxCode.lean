module

public import Idempotent_Ultrafilters.RelBox
public import Idempotent_Ultrafilters.RelPlayPath
public import Idempotent_Ultrafilters.UniverseEnlarge

/-! # Codes and projections of internal rectangles -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Box

open ForcingName Set
open Selective (Near)

variable {M : Set V} {r : Mixed.Family}

noncomputable def code (Q : Box M r) :=
  ZFSet.pair (real Q.D) (ZFSet.pair (real Q.x) (real Q.y))

theorem carrier (h : TransitiveZF M) (hr : IsUF M r) :
    ∃ B ∈ M, ∀ z, z ∈ B ↔ ∃ Q : Box M r, Q.code = z := by
  obtain ⟨A,ha,ea⟩ := cross_mem h (reals_mem h) (reals_mem h)
  obtain ⟨B,hb,eb⟩ := cross_mem h hr.internal ha
  refine ⟨B,hb,fun z => (eb z).trans ?_⟩
  constructor
  · rintro ⟨b,hb',a,ha',rfl⟩
    obtain ⟨D,hd,rfl⟩ := mem_family_iff.mp hb'
    obtain ⟨c,hc,d,hd',rfl⟩ := (ea _).mp ha'
    obtain ⟨x,hx,rfl⟩ := mem_family_iff.mp hc
    obtain ⟨y,hy,rfl⟩ := mem_family_iff.mp hd'
    exact ⟨⟨D,hd,x,y,hx,hy⟩,rfl⟩
  · rintro ⟨Q,rfl⟩
    exact ⟨_,mem_family.mpr Q.large,_,(ea _).mpr
      ⟨_,mem_family.mpr Q.hx,_,mem_family.mpr Q.hy,rfl⟩,rfl⟩

inductive Field where | mask | left | right

def part (a : Field) (D x y : Set ℕ) :=
  match a with
  | .mask => D
  | .left => x
  | .right => y

def read (M : Set V) (a : Field) (z : V) : Set ℕ :=
  {n | ∃ D ∈ reals M, ∃ x ∈ reals M, ∃ y ∈ reals M,
    ZFSet.pair (real D) (ZFSet.pair (real x) (real y)) = z ∧ n ∈ part a D x y}

theorem read_code (hr : IsUF M r) (Q : Box M r) (a : Field) :
    read M a Q.code = part a Q.D Q.x Q.y := by
  ext n
  constructor
  · rintro ⟨D,_,x,_,y,_,e,hn⟩
    simp only [code,ZFSet.pair_inj,real_inj.eq_iff] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact hn
  · exact fun e => ⟨_,hr.subset Q.large,_,Q.hx,_,Q.hy,rfl,e⟩

variable {k : ℕ} {x y : Env k → V}

theorem read_term (h : TransitiveZF M) (a : Field) (hx : Term M x) :
    RealTerm M fun v => read M a (x v) := by
  apply realAbstraction h (fun v n => n ∈ read M a (x v))
  apply exReal h
  apply exReal h
  apply exReal h
  have i := ((first M k).num h).lift.lift.lift
  have d := ((first M (k+1)).toReal h).weaken.weaken
  have u := ((first M (k+2)).toReal h).weaken
  have w := (first M (k+3)).toReal h
  apply ((d.pair (u.pair w h) h).eq hx.weaken.weaken.weaken.weaken).and
  apply FilterTest.digit i
  cases a
  · exact d
  · exact u
  · exact w

def Shrinks (M : Set V) (q p : V) :=
  read M .mask q ⊆ read M .mask p ∧
    Near (read M .mask p) (read M .left p) (read M .left q) ∧
    Near (read M .mask p) (read M .right p) (read M .right q)

theorem shrinks_code (hr : IsUF M r) (Q R : Box M r) :
    Shrinks M Q.code R.code ↔ Q.Inside R := by
  simp only [Shrinks,read_code hr,part,Inside,Has]

theorem shrinks_def (h : TransitiveZF M) (hx : Term M x) (hy : Term M y) :
    Definable M fun v => Shrinks M (x v) (y v) := by
  have d := read_term h .mask hy
  exact (subsetReal h (read_term h .mask hx) d).and
    ((near_def h d (read_term h .left hy) (read_term h .left hx)).and
    (near_def h d (read_term h .right hy) (read_term h .right hx)))

end Idempotent_Ultrafilters.Universe.Rel.Box
