module

public import Idempotent_Ultrafilters.RelFamily
public import Idempotent_Ultrafilters.SelectivePlay
public import Idempotent_Ultrafilters.UniverseAlgebra

/-! # Freezing off a set of coordinates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

open Selective

def patchTest (M : Set V) (D w : Set ℕ) (u : Mixed.Family) :=
  {x ∈ reals M | fill D w x ∈ u}

variable {D w x : Set ℕ}

theorem fill_mem (h : TransitiveZF M) (hd : D ∈ reals M) (hw : w ∈ reals M)
    (hx : x ∈ reals M) : fill D w x ∈ reals M :=
  union_real h (diff_real h hw hd) (inter_mem_reals h hx hd)

theorem fill_term (h : TransitiveZF M) {k : ℕ} {D w x : Env k → Set ℕ}
    (hd : RealTerm M D) (hw : RealTerm M w) (hx : RealTerm M x) :
    RealTerm M fun v => fill (D v) (w v) (x v) := by
  let i := (first M k).num h
  apply realAbstraction h (fun v j => j ∈ fill (D v) (w v) (x v))
  have d := FilterTest.digit i hd.weaken
  exact ((FilterTest.digit i hw.weaken).and d.neg).or ((FilterTest.digit i hx.weaken).and d)

theorem patchTest_term (h : TransitiveZF M) {k : ℕ} {D w : Env k → Set ℕ} {u : Env k → Mixed.Family}
    (hd : RealTerm M D) (hw : RealTerm M w) (hu : Term M fun v => family (u v)) :
    Term M fun v => family (patchTest M (D v) (w v) (u v)) := by
  apply familyAbstraction h (fun v a => fill (D v) (w v) a ∈ u v)
  exact ((fill_term h hd.weaken hw.weaken ((first M k).toReal h)).mem hu.weaken).congr
    fun _ _ => mem_family

theorem patchTest_mem (h : TransitiveZF M) (hd : D ∈ reals M) (hw : w ∈ reals M)
    (hu : family u ∈ M) : family (patchTest M D w u) ∈ M :=
  (patchTest_term (D := fun _ : Env 0 => D) (w := fun _ => w) (u := fun _ => u) h
    (Term.param hd) (Term.param hw) (Term.param hu)).closed Fin.elim0 (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe.Rel
