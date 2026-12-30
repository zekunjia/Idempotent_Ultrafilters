module

public import Idempotent_Ultrafilters.LawProgramComplete
public import Idempotent_Ultrafilters.LawProgramColumn
public import Idempotent_Ultrafilters.LawBoundedReading
public import Idempotent_Ultrafilters.MassCodedCoupling
public import Idempotent_Ultrafilters.LawProgramSelector
public import Idempotent_Ultrafilters.LawProgramHit

/-! # The pointwise certificate for decoded ground tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} (d : System N W v R)

set_option synthInstance.maxSize 512

open Rel.Profile.Tag

variable {M D : Set V} {K : V} {G : Set (P K)}
  {e : InaccessibleCut M D K} {h : TransitiveZF M}
  (hm : M.Countable) (hc : InternalChoice M) (hl : build M ∅ = M)
  (hg : (site h e.height).GroundGeneric G)
  (m : Intermediate e h G N) (r : BranchReflection N v R)
  (free : Mixed.FreeOn (reals N) v)

def Direct (s : ℕ → Member d.B) (T : Law.Tests) :=
  ∀ H, d.stage.site.GroundGeneric H → ∀ z : Law.Sample,
    (∀ i, z.1 (numbers.symm i) = true ↔ d.stage.Hit H (d.seed i)) →
    (∀ i, z.2 i = true ↔ d.stage.Hit H (d.answer (s i).val)) →
    ∀ i m, T i z m = true ↔ m ∈ d.filterRow H (s i)

theorem direct_queries (hn : N.Countable) (f : ℕ → Program N) (k : ℕ → ℕ)
    (op : ∀ i, 3 ≤ opcode (f i).raw (k i))
    {C : Listing} (eq : ∀ i, C.term i = (f i).tree (k i))
    (ix : ∀ i j, (f i).below (k i) j → ∃ b, C.index i j = some b ∧ f b = f i ∧ k b = j) :
    d.Direct (fun i => (f i).gateLabel d (k i)) C.tests := by
  intro H gen z seed ans i m
  rw [Listing.tests,eq]
  refine (f i).tree_hit d hn gen (op i) (z.1,C.answers i z) seed ?_ m
  intro j hj
  obtain ⟨b,p,a,c⟩ := ix i j hj
  have q := ans b
  dsimp only at q
  rw [a,c] at q
  simpa only [Listing.answers,p,Option.map_some,Option.getD_some] using q

include hm hc hg m free in
theorem full_region (d : System N ((site h e.height).ext G) v R)
    {s : ℕ → Member d.B} {T : Law.Tests}
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (q : d.Complete s) (a : d.Direct s T) :
    let W := (site h e.height).ext G
    ∃ u ∈ reals W, ∃ f, MapCode W f ∧
      (d.law.map (sample numbers.toEmbedding s)).toMeasure (Sample.region u) = 1 ∧
      ∀ z ∈ Sample.region u, d.Single s numbers.toEmbedding T univ z ∧
        ∀ i k, T i z k = Rel.Profile.Tag.reading f i z k := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  have dc := ((site h e.height).full_choice h hg.1 hw hc).dependentChoice hw
  have inc := m.sub hg
  obtain ⟨sb,sc⟩ := mass_size e h hc hg m d.choice d.universe_mem d.hered d.sub d.stage rfl
  have cover := mass_cover e h hc hg m d.choice d.stage.site.inside sc
  have sp := small_power_of_cover e h hc hg m d.stage.site.inside cover
  obtain ⟨u,mu,big,ok⟩ := ListAll.certified_region (m.countable hm) hw dc inc sb sc sp free.univ
    ms (fun mp => q.selector_hits hw inc ms (m.countable hm) free.univ mp)
  obtain ⟨f,mf,copy⟩ := q.address hw inc ms
  refine ⟨u,mu,f,mf,big,fun z hz => ?_⟩
  obtain ⟨H,gen,resp,seed,ans⟩ := ok z hz
  have cert := resp.single (c := numbers) q gen seed ans (a H gen z seed ans)
  exact ⟨cert,fun i k => Bool.eq_iff_iff.mpr (Complete.copies_answer cert (copy i k)).symm⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
