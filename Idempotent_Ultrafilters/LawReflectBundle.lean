module

public import Idempotent_Ultrafilters.LawReflectSingle
public import Idempotent_Ultrafilters.MassCopyIndex
public import Idempotent_Ultrafilters.MassObserveBundle
public import Idempotent_Ultrafilters.RelTagReading

/-! # Comparison on genuine sample codes in every positive compact test

A constant row copies each selected digit. Simultaneous return to just
this row identifies the digit with its answer. This is a pointwise
calculation on the reflected filter, not an appeal to a conull event.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set Words Collapse

set_option synthInstance.maxSize 512

theorem ListAll.reading_on_filter {N W : Set V} {v : Mixed.Family} {R X : Set ℕ}
    {d : System N W v R} (l : d.ListAll) {H : Set d.stage.P} {z : Law.Sample}
    (ok : d.Responses X H)
    (profile : ∀ i, z.2 i = true ↔ d.stage.Hit H (d.answer (l.pos i).val)) :
    ∀ i m, Rel.Profile.Tag.reading l.address i z m = true ↔ m ∈ d.filterRow H (l.pos i) := by
  intro i m
  let j := l.address (Bases.cell i m)
  obtain ⟨k,_,_,ret⟩ := ok.2.2 {l.pos j} 0
  have eq := (profile j).trans (ret _ (Finset.mem_singleton_self _)).symm
  apply eq.trans
  change d.stage.Hit H (row N (coords N d.H) (l.pos j).val k) ↔ _
  rw [show row N (coords N d.H) (l.pos j).val k = _ from l.located i m k]
  rfl

namespace Bundle

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M} {F : Words.Family} {r : Set ℕ}
  (b : Bundle e h G F r) (hm : M.Countable) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G)

include hm hc hg

theorem compact_single {L : Mixed.Family} (ml : family L ∈ (site h e.height).ext G)
    (pos : (b.listing.law numbers).toMeasure (Dyadic.samples (Dyadic.weave numbers) L) ≠ 0) :
    ∃ z ∈ Dyadic.samples (Dyadic.weave numbers) L,
      Rel.Profile.Tag.raw z ∈ reals ((site h e.height).ext G) ∧
      b.data.Single b.listing.pos numbers.toEmbedding
        (Rel.Profile.Tag.reading b.listing.address) univ z := by
  have hw := (site h e.height).generic_extension h hg
  have ms := b.listing.available_pos hw (b.mid.sub hg)
  have u := b.select.1.univ
  obtain ⟨H,gen,_,_,z,hz,mz,seed,profile,resp⟩ := b.data.sample_filter e h hm hc hg b.mid
    b.listing.pos ms u (b.select.1.subset u) ml pos
  exact ⟨z,hz,mz,Responses.single (d := b.data) (c := numbers) resp b.listing.complete gen
    seed profile (b.listing.reading_on_filter resp profile)⟩

theorem compact_reads
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! a : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) a Y)
    {L : Mixed.Family} (ml : family L ∈ (site h e.height).ext G)
    (pos : (b.listing.law numbers).toMeasure (Dyadic.samples (Dyadic.weave numbers) L) ≠ 0) :
    ∃ z ∈ Dyadic.samples (Dyadic.weave numbers) L,
      Rel.Profile.Tag.raw z ∈ reals ((site h e.height).ext G) ∧
      Reading e h G b.small F (Rel.Profile.Tag.reading b.listing.address) z := by
  obtain ⟨z,hz,mz,cert⟩ := b.compact_single hm hc hg ml pos
  exact ⟨z,hz,mz,b.listing.reading e h hc hg b.mid b.parameter compare cert mz⟩

end Bundle

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
