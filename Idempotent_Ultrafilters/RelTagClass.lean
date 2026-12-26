module

public import Idempotent_Ultrafilters.RelTagDecode
public import Idempotent_Ultrafilters.RelTagSigns
public import Idempotent_Ultrafilters.RelFamily

/-! # Classes of realizable samples with a common sound bit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

variable {f} {F : Words.Family}

def good (M : Set V) (f : ℕ → ℕ) (F : Words.Family) (b : Bool) : Mixed.Family :=
  {x ∈ reals M | (∃ Y ∈ reals M, Follows f x Y) ∧
    ∀ Y ∈ reals M, Follows f x Y → SoundOn F (Arrays.mask (wordsOf x)) b Y}

theorem good_mem (h : TransitiveZF M) (mf : MapCode M f) (int : Arrays.Internal M F)
    (b : Bool) : family (good M f F b) ∈ M := by
  have x := (first M 0).toReal h
  have y := (first M 1).toReal h
  have d := follows_def h mf x.weaken y
  have t := sound_def h int b (wordsOf_term h x.weaken) y
  exact (familyAbstraction h (fun _ : Env 0 => fun x =>
    (∃ Y ∈ reals M, Follows f x Y) ∧
      ∀ Y ∈ reals M, Follows f x Y → SoundOn F (Arrays.mask (wordsOf x)) b Y)
    ((exReal h _ d).and (FilterTest.forallReal h _ (d.imp t)))).closed
      Fin.elim0 (fun i => Fin.elim0 i)

theorem good_iff (b : Bool) : raw s ∈ good M f F b ↔ raw s ∈ reals M ∧
    (∃ Y ∈ reals M, Realizes (reading f) s Y) ∧
    ∀ Y ∈ reals M, Realizes (reading f) s Y → SoundOn F (support s.1) b Y := by
  simp only [good,mem_ofPred_eq,follows_raw,wordsOf_raw]

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
