module

public import Idempotent_Ultrafilters.RelTagValues
public import Idempotent_Ultrafilters.UniverseInfinite

/-! # First-order tests on codes of whole samples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

def wordsOf (x : Set ℕ) : Set ℕ := {n | ∃ i, n = i+1 ∧ i+i ∈ x}

def Follows (x Y : Set ℕ) : Prop :=
  Y.Infinite ∧ ∀ i, ∃ k, ∀ m ∈ Y, k ≤ m →
    (let j := f (Bases.cell i m); j+j+1 ∈ x ↔ i+i+1 ∈ x)

theorem wordsOf_raw (s : Sample) : Arrays.mask (wordsOf (raw s)) = support s.1 := by
  ext w
  change (∃ i, encode w = i+1 ∧ i+i ∈ raw s) ↔ _
  have p := lo_lt_encode w
  constructor
  · rintro ⟨i,u,t⟩
    rwa [even_bit,← u,decode_encode] at t
  · exact fun a => ⟨encode w-1,by omega,by
      rwa [even_bit,show encode w - 1 + 1 = encode w by omega,decode_encode]⟩

theorem follows_raw (s : Sample) (Y : Set ℕ) :
    Follows f (raw s) Y ↔ Realizes (reading f) s Y := by
  simp only [Follows,Realizes,tail_bit]

variable {f} {k : ℕ} {x y : Env k → Set ℕ}

theorem wordsOf_term (h : TransitiveZF M) (hx : RealTerm M x) :
    RealTerm M (fun v => wordsOf (x v)) := by
  apply realAbstraction h (fun v n => ∃ i, n = i+1 ∧ i+i ∈ x v)
  apply exNat h
  have i := (first M (k+1)).num h
  exact (eqNat ((first M k).num h).lift (i.succ h)).and
    (FilterTest.digit (plus h i i) hx.weaken.weaken)

theorem follows_def (h : TransitiveZF M) (mf : MapCode M f)
    (hx : RealTerm M x) (hy : RealTerm M y) :
    Definable M fun v => Follows f (x v) (y v) := by
  apply (infinite_def h hy).and
  apply allNat h
  apply exNat h
  apply allNat h
  have i := ((first M k).num h).lift.lift
  have l := ((first M (k+1)).num h).lift
  have m := (first M (k+2)).num h
  have j := apply_number h (f := f) mf (numbered h i m)
  have t := hx.weaken.weaken.weaken
  exact (FilterTest.digit m hy.weaken.weaken.weaken).imp ((Diagonal.le l m).imp
    ((FilterTest.digit ((plus h j j).succ h) t).iff (FilterTest.digit ((plus h i i).succ h) t)))

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
