module

public import Idempotent_Ultrafilters.MassObserveDigits
public import Idempotent_Ultrafilters.LawSingleSound
public import Idempotent_Ultrafilters.TransferExtraMarginal
public import Idempotent_Ultrafilters.TransferExtraComparison
public import Idempotent_Ultrafilters.TransferExtraEnumeration

/-! # Simultaneous coded samples, free ultrafilters and the comparison bit -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law.Orbit Collapse RelativeL

set_option synthInstance.maxSize 512

variable {M D : Set V} {K : V} {G : Set (P K)}
  (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G)

/-- Information recovered from a single sample code. In particular one
ultrafilter works for every realizer, not just a selected realizer. -/
def Reading (G : Set (P K)) (N : Set V) (F : Words.Family) (T : Law.Tests)
    (z : Law.Sample) : Prop :=
  let W := (site h e.height).ext G
  (∃ Y ∈ reals W, Law.Realizes T z Y) ∧
  (∃ U, Intermediate e h G U ∧ N ⊆ U ∧
    (∃ A ∈ reals U, Arrays.mask A = support z.1) ∧
    family (answerFamily T z) ∈ U ∧
    Mixed.FreeOn (reals U) (answerFamily T z) ∧
    ∀ Y, Law.Realizes T z Y → Pseudo (answerFamily T z) Y) ∧
  ∃ b : Bool, ∀ Y ∈ reals W, Law.Realizes T z Y → SoundOn F (support z.1) b Y

namespace ListAll

variable (m : Intermediate e h G N) {d : System N ((site h e.height).ext G) v R}
  (l : d.ListAll)

include hc hg m in
theorem reading {X : Set ℕ} {z : Law.Sample} {T : Law.Tests}
    {F : Words.Family} {r : Set ℕ} (mr : r ∈ reals N)
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! b : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) b Y)
    (cert : d.Single l.pos numbers.toEmbedding T X z)
    (mz : Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals ((site h e.height).ext G)) :
    Reading e h G N F T z := by
  have hw := (site h e.height).generic_extension h hg
  have col := l.column hw (m.sub hg) cert mz 0
  have pos := l.available_pos hw (m.sub hg)
  have a := cert.coded e h hc hg m l.complete pos col shifted_mask
  exact ⟨a.1,a.2,cert.sound e h hc hg m l.complete pos col shifted_mask mr compare⟩

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
