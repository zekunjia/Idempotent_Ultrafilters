module

public import Idempotent_Ultrafilters.UniverseAbstract

/-! # Internal translates and the double membership test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {k : ℕ} {M : Set V} {A : Env k → Set ℕ} {n : Env k → ℕ} {x : Env k → V}

theorem shifted (h : TransitiveZF M) (ha : RealTerm M A) (hn : Number M n) :
    RealTerm M fun v => {m | m + n v ∈ A v} := by
  apply realAbstraction h
  exact ((plus h ((first M k).num h) hn.lift).mem ha.weaken).congr fun _ _ => mem_real

theorem reads (h : TransitiveZF M) (ha : RealTerm M A) (hx : Term M x) :
    RealTerm M fun v => {j | real {m | m + j ∈ A v} ∈ x v} := by
  apply realAbstraction h
  exact (shifted h ha.weaken ((first M k).num h)).mem hx.weaken

theorem shifts_mem (h : TransitiveZF M) {B : Set ℕ} (hb : B ∈ reals M)
    {W : Mixed.Family} (hw : family W ∈ M) :
    (∀ j, {m | m + j ∈ B} ∈ reals M) ∧ {j | {m | m + j ∈ B} ∈ W} ∈ reals M := by
  have ha : RealTerm M (fun _ : Env 0 => B) := Term.param hb
  constructor
  · intro j
    have hn : Number M (fun _ : Env 0 => j) := Term.param (nat_mem_model h j)
    exact (shifted h ha hn).closed Fin.elim0 (fun i => Fin.elim0 i)
  · have hh := (reads h ha (Term.param hw)).closed Fin.elim0 (fun i => Fin.elim0 i)
    simp only [mem_family] at hh
    exact hh

def IdemTest (M : Set V) (w : V) :=
  ∀ B ∈ reals M, real B ∈ w ↔ real {j | real {m | m + j ∈ B} ∈ w} ∈ w

theorem idemTest_family {W : Mixed.Family} :
    IdemTest M (family W) ↔ Mixed.IdempotentOn (reals M) W := by
  simp only [IdemTest,Mixed.IdempotentOn,mem_family]

theorem idemTest_def (h : TransitiveZF M) (hx : Term M x) :
    Definable M (fun v => IdemTest M (x v)) := by
  let a := (first M k).toReal h
  have e := (a.mem hx.weaken).iff ((reads h a hx.weaken).mem hx.weaken)
  have sel := exReal h (fun v : Env k => fun B =>
    ¬ (real B ∈ x v ↔ real {j | real {m | m + j ∈ B} ∈ x v} ∈ x v)) e.neg
  exact sel.neg.congr fun v _ => by simp [IdemTest]

end Idempotent_Ultrafilters.Universe
