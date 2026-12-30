module

public import Idempotent_Ultrafilters.TowerRecursion
public import Idempotent_Ultrafilters.TowerStage
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.UniverseZorn

/-! # Recovering a countable cofinal subsystem of a coded tower -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set

noncomputable section


/-- Each row of the history carries an ordinal height, a surjection onto it,
a real to be listed, and the current reservoir. -/
def state (c g : V) (r Y : Set ℕ) :=
  ZFSet.pair c (ZFSet.pair g (ZFSet.pair (real r) (real Y)))

def ht (a : V) := leftPart (rightPart a)
def enumeration (a : V) := leftPart (rightPart (rightPart a))
def listed (a : V) := asReal (leftPart (rightPart (rightPart (rightPart a))))
def pool (a : V) := asReal (rightPart (rightPart (rightPart (rightPart a))))

/-- E has a row (c,(d,l)) at the height c, where l maps d cofinally into c. -/
def LadderAt (E c : V) :=
  ∃ d ∈ c, ∃ l : V, ZFSet.pair c (ZFSet.pair d l) ∈ E ∧ Functional l ∧
    ∀ t ∈ c, ∃ j ∈ d, ∃ u ∈ c, ZFSet.pair j u ∈ l ∧ t ∈ u

def Highest (F a : V) := ∀ b ∈ F, ht b = ht a ∨ ht b ∈ ht a

def Ceiling (F c : V) :=
  (∀ b ∈ F, ht b ∈ c) ∧ ∀ t ∈ c, ∃ b ∈ F, t ∈ ht b

def Above (F t a : V) :=
  t ∈ ht a ∧ ∀ b ∈ F, ht b ∈ ht a → t ∉ ht b

/-- First use the earliest sufficiently high row to enumerate the domain
of the ladder. Then follow the ladder and select the first row above it. -/
def Request (E F : V) (n : ℕ) (a : V) :=
  Highest F a ∨ ∃ w ∈ E, Ceiling F (leftPart w) ∧
    ∃ b ∈ F, Above F (leftPart (rightPart w)) b ∧
    ∃ j ∈ leftPart (rightPart w), ZFSet.pair (nat n) j ∈ enumeration b ∧
    ∃ u ∈ leftPart w, ZFSet.pair j u ∈ rightPart (rightPart w) ∧ Above F u a

def Fits (E F : V) (n k : ℕ) := ∀ a ∈ F, Request E F n a → k ∈ pool a

variable {M : Set V} {k : ℕ} {a b c f e : Env k → V} {i j : Env k → ℕ}

theorem ht_term (h : TransitiveZF M) (ha : Term M a) :
    Term M fun v => ht (a v) := (ha.rightPart h).leftPart h

theorem enum_term (h : TransitiveZF M) (ha : Term M a) :
    Term M fun v => enumeration (a v) := ((ha.rightPart h).rightPart h).leftPart h

theorem pool_term (h : TransitiveZF M) (ha : Term M a) :
    RealTerm M fun v => pool (a v) :=
  ((((ha.rightPart h).rightPart h).rightPart h).rightPart h).toReal h

theorem above_def (h : TransitiveZF M) (hf : Term M f) (hc : Term M c) (ha : Term M a) :
    Definable M fun v => Above (f v) (c v) (a v) := by
  have t := ht_term h ha
  apply (hc.mem t).and
  apply ball h hf
  have z := ht_term h (first M k)
  exact (z.mem t.weaken).imp (hc.weaken.mem z).neg

theorem ceiling_def (h : TransitiveZF M) (hf : Term M f) (hc : Term M c) :
    Definable M fun v => Ceiling (f v) (c v) := by
  unfold Ceiling
  apply Definable.and
  · apply ball h hf
    exact (ht_term h (first M k)).mem hc.weaken
  · apply ball h hc
    apply bex h hf.weaken
    exact (first M k).weaken.mem (ht_term h (first M (k+1)))

theorem request_def (h : TransitiveZF M) (he : Term M e) (hf : Term M f)
    (hi : Number M i) (ha : Term M a) :
    Definable M fun v => Request (e v) (f v) (i v) (a v) := by
  unfold Request Highest
  apply Definable.or
  · apply ball h hf
    have z := ht_term h (first M k)
    exact (z.eq (ht_term h ha).weaken).or (z.mem (ht_term h ha).weaken)
  apply bex h he
  have w := first M k
  have c' := w.leftPart h
  have d := (w.rightPart h).leftPart h
  have l := (w.rightPart h).rightPart h
  apply (ceiling_def h hf.weaken c').and
  apply bex h hf.weaken
  have y := first M (k+1)
  apply (above_def h hf.weaken.weaken d.weaken y).and
  apply bex h d.weaken
  have z := first M (k+2)
  apply ((hi.lift.lift.lift.pair z h).mem (enum_term h y.weaken)).and
  apply bex h c'.weaken.weaken
  have t := first M (k+3)
  exact ((z.weaken.pair t h).mem l.weaken.weaken.weaken).and
    (above_def h hf.weaken.weaken.weaken.weaken t ha.weaken.weaken.weaken.weaken)

theorem fits_def (h : TransitiveZF M) (he : Term M e) (hf : Term M f)
    (hi : Number M i) (hj : Number M j) :
    Definable M fun v => Fits (e v) (f v) (i v) (j v) := by
  unfold Fits
  apply ball h hf
  exact (request_def h he.weaken hf.weaken hi.lift (first M k)).imp
    (FilterTest.digit hj.lift (pool_term h (first M k)))

end

end Idempotent_Ultrafilters.Universe.Tower
