module

public import Idempotent_Ultrafilters.LawSingleRecovery
public import Idempotent_Ultrafilters.TransferExtraComparison

/-! # Small extensions and a common bit on every internal realizer -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words Collapse

variable {M D N : Set V} {v : Mixed.Family} {R X : Set ℕ}
  {K : V} {G : Set (P K)} {c : Word ↪ ℕ} {T : Law.Tests} {z : Law.Sample}

set_option synthInstance.maxSize 512

variable (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)
  {d : System N ((site h e.height).ext G) v R} {s : ℕ → Member d.B}

include hc hg m

theorem Single.intermediate (a : d.Single s c T X z) (f : d.Complete s)
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (mp : {i | T i z 0 = true} ∈ reals ((site h e.height).ext G)) :
    ∃ U, Intermediate e h G U ∧ N ⊆ U ∧
      (∃ A ∈ reals U, c ⁻¹' A = support z.1) ∧
      range (Law.testSet T z) = reals U ∧ family (answerFamily T z) ∈ U ∧
      Mixed.FreeOn (reals U) (answerFamily T z) ∧
      ∀ Y, Law.Realizes T z Y → Pseudo (answerFamily T z) Y := by
  obtain ⟨_,J,jg,j0,seed,cov,inside,ultra,_,_,every⟩ := a
  have hw := (site h e.height).generic_extension h hg
  have labels := f.recover hw (m.sub hg) ms jg mp (fun i => j0 i 0)
  have size := (mass_size e h hc hg m d.choice d.universe_mem d.hered d.sub d.stage rfl).2
  obtain ⟨B,mb,g,df,onto⟩ := mass_cover e h hc hg m d.choice d.stage.site.inside size
  have inter := m.extend_covered hc hg d.stage.site mb df onto jg labels
  exact ⟨_,inter,d.stage.site.includes d.model jg.1,seed,cov,inside,ultra,every⟩

/-- The comparison is invoked at the extension of the system, with
the same distinguished parameter as in its ground. -/
theorem Single.sound (a : d.Single s c T X z) (f : d.Complete s)
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (mp : {i | T i z 0 = true} ∈ reals ((site h e.height).ext G))
    (ec : ∀ U, TransitiveZF U → ∀ A ∈ reals U, ∃ A' ∈ reals U, Arrays.mask A' = c ⁻¹' A)
    {F : Words.Family} {r : Set ℕ} (mr : r ∈ reals N)
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! b : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) b Y) :
    ∃ b : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
      Law.Realizes T z Y → SoundOn F (support z.1) b Y := by
  obtain ⟨U,iu,sub,⟨A,ma,eq⟩,_,mw,fw,pseudo⟩ := a.intermediate e h hc hg m f ms mp
  obtain ⟨A',ma',ea'⟩ := ec U iu.zf A ma
  obtain ⟨b,ok,_⟩ := compare U iu (sub (mem_reals.mp mr)) A' ma' _ mw fw
  rw [← ea'.trans eq]
  exact ⟨b,fun Y my hy => ok Y my (pseudo Y hy)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
