module

public import Idempotent_Ultrafilters.RelTagReading
public import Idempotent_Ultrafilters.UniverseThin
public import Idempotent_Ultrafilters.UniverseEncoding

/-! # Internal form of the tagged agreement equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

def Check (J : Mixed.Family) (A R : Set ℕ) : Prop :=
  header R ∈ J ∧ (∀ n, n+1 ∈ A ↔ n+n ∈ header R) ∧
  ∀ i m, Bases.cell i (m+1) ∈ R ↔
    (let j := f (Bases.cell i (m+1)); j+j+1 ∈ header R ↔ i+i+1 ∈ header R)

variable {f} {k : ℕ} {a r : Env k → Set ℕ}

theorem header_term (h : TransitiveZF M) (hr : RealTerm M r) :
    RealTerm M (fun v => header (r v)) := by
  apply realAbstraction h (fun v i => Bases.cell i 0 ∈ r v)
  exact FilterTest.digit (numbered h ((first M k).num h)
    (Term.param (nat_mem_model h 0))) hr.weaken

theorem check_def (h : TransitiveZF M) (mf : MapCode M f)
    {J : Mixed.Family} (mj : family J ∈ M) (ha : RealTerm M a) (hr : RealTerm M r) :
    Definable M fun v => Check f J (a v) (r v) := by
  have x := header_term h hr
  apply ((x.mem (Term.param mj)).congr (Q := fun v => header (r v) ∈ J)
    fun _ _ => mem_family).and
  apply Definable.and
  · apply allNat h
    have n := (first M k).num h
    exact (FilterTest.digit (n.succ h) ha.weaken).iff
      (FilterTest.digit (plus h n n) x.weaken)
  · apply allNat h
    apply allNat h
    have i := ((first M k).num h).lift
    have m := (first M (k+1)).num h
    have p := numbered h i (m.succ h)
    have j := apply_number h (f := f) mf p
    exact (FilterTest.digit p hr.weaken.weaken).iff
      ((FilterTest.digit ((plus h j j).succ h) x.weaken.weaken).iff
       (FilterTest.digit ((plus h i i).succ h) x.weaken.weaken))

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
