module

public import Idempotent_Ultrafilters.UniformSat
public import Idempotent_Ultrafilters.UniverseNumbers

/-! # Finite parameter lists for satisfaction over a set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Bounded

open ForcingName Set

variable {M N : Set V}

variable {W s : V} {n k : ℕ}

def Assigned (W s : V) (n : ℕ) :=
  ∀ i ∈ nat n, ∃ y ∈ W, ∀ z ∈ W, ZFSet.pair i z ∈ s ↔ z = y

theorem assigned_def (h : TransitiveZF M) {w a : Env k → V} {j : Env k → ℕ}
    (hw : Term M w) (ha : Term M a) (hj : Number M j) :
    Definable M fun v => Assigned (w v) (a v) (j v) := by
  unfold Assigned
  apply Tower.ball h hj
  apply Tower.bex h hw.weaken
  apply Tower.ball h hw.weaken.weaken
  exact (ha.weaken.weaken.weaken.relation (first M k).weaken.weaken (first M (k+2)) h).iff
    ((first M (k+2)).eq (first M (k+1)).weaken)

theorem assigned_iff : Assigned W s n ↔
    ∃ v : Env n, (∀ i, v i ∈ W) ∧ Tracks W s v := by
  constructor
  · intro a
    have f (i : Fin n) := a (nat i) (mem_nat_iff.mpr ⟨_,i.isLt,rfl⟩)
    choose v hv e using f
    exact ⟨v,hv,e⟩
  · rintro ⟨v,hv,e⟩ i hi
    obtain ⟨j,hj,rfl⟩ := mem_nat_iff.mp hi
    exact ⟨_,hv ⟨j,hj⟩,e ⟨j,hj⟩⟩

theorem Evaluates.has_tracks (h : Evaluates M) (hw : W ∈ M) {v : Env n}
    (hv : ∀ i, v i ∈ W) : ∃ s ∈ M, Stack W s ∧ Tracks W s v := by
  induction n with
  | zero => exact ⟨∅,h.natural 0,fun _ he => False.elim (ZFSet.notMem_empty _ he),
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨s,ms,_,e⟩ := ih (v := drop v) (fun i => hv i.succ)
    obtain ⟨t,mt,st,p⟩ := h.extend hw ms (hv 0)
    have eq : Fin.cons (v 0) (drop v) = v := by
      funext i
      cases i using Fin.cases <;> rfl
    exact ⟨t,mt,st,eq ▸ p.tracks_of_nat h.natural e⟩

theorem has_tracks (h : TransitiveZF M) (hw : W ∈ M) {v : Env n}
    (hv : ∀ i, v i ∈ W) : ∃ s ∈ M, Stack W s ∧ Tracks W s v :=
  (Evaluates.zf h).has_tracks hw hv

def Realizes (M : Set V) (W r s x : V) :=
  ∃ S ∈ M, Certificate M W S ∧ ∃ T ∈ M, ZFSet.pair r T ∈ S ∧
    ∃ t ∈ M, Stack W t ∧ Push M W s x t ∧ t ∈ T

theorem realizes_def (h : TransitiveZF M) {w r a x : Env k → V}
    (hw : Term M w) (hr : Term M r) (ha : Term M a) (hx : Term M x) :
    Definable M fun v => Realizes M (w v) (r v) (a v) (x v) := by
  unfold Realizes
  apply Hierarchy.exValue
  apply (certificate_def h hw.weaken (first M k)).and
  apply Hierarchy.exValue
  apply ((first M k).weaken.relation hr.weaken.weaken (first M (k+1)) h).and
  apply Hierarchy.exValue
  have t := first M (k+2)
  have y := hw.weaken.weaken.weaken
  exact (stack_def h y t).and
    ((push_def h y ha.weaken.weaken.weaken hx.weaken.weaken.weaken t).and
      (t.mem (first M (k+1)).weaken))

theorem Evaluates.realizes (h : Evaluates M) (hw : W ∈ M) {x : V} (hx : x ∈ W)
    {v : Env n} (hv : ∀ i, v i ∈ W) (hs : s ∈ M) (tr : Tracks W s v)
    (φ : Formula (n+1)) (hc : Certified M W (code φ)) :
    Realizes M W (code φ) s x ↔ φ.sat {y | y ∈ W} (Fin.cons x v) := by
  have mem := Definable.cons_mem (M := {y | y ∈ W}) (v := v) (x := x) hx hv
  constructor
  · rintro ⟨S,_,cert,T,mt,entry,t,mt',st,p,e⟩
    exact (h.sound hw cert φ mt entry mem mt' st (p.tracks_of_nat h.natural tr)).mp e
  · intro sat
    obtain ⟨S,ms,cert,T,mt,entry⟩ := hc
    obtain ⟨t,mt',st,p⟩ := h.extend hw hs hx
    exact ⟨S,ms,cert,T,mt,entry,t,mt',st,p,
      (h.sound hw cert φ mt entry mem mt' st (p.tracks_of_nat h.natural tr)).mpr sat⟩

theorem realizes_iff (h : TransitiveZF M) (hw : W ∈ M) {x : V} (hx : x ∈ W)
    {v : Env n} (hv : ∀ i, v i ∈ W) (hs : s ∈ M) (tr : Tracks W s v)
    (φ : Formula (n+1)) :
    Realizes M W (code φ) s x ↔ φ.sat {y | y ∈ W} (Fin.cons x v) :=
  (Evaluates.zf h).realizes hw hx hv hs tr φ (code_certified h hw φ)

end Idempotent_Ultrafilters.Universe.Bounded
