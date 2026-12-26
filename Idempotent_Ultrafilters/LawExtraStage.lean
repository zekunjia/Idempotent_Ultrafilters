module

public import Idempotent_Ultrafilters.LawExtraOrdinal

/-! # Reservoir and law chosen before any ground-coded coupling searches -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open Set Filter MeasureTheory Words ForcingName
open Law.Orbit (Listing Solution)
open scoped Classical

variable {M N D : Set V} {K : V} {G : Set (P K)}

/-- The ordinal comparison is simultaneous over all listings admitting a
presentation by lookup bits in the intermediate model. The final mask and
subreservoir need only be in the outer model. -/
theorem reflecting_table (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let W := (site h e.height).ext G
    ∀ z ∈ reals W, ∀ D₀ ∈ reals W, D₀.Infinite →
      ∃ N : Set V, ∃ w : Mixed.Family, ∃ R ∈ reals W,
        Intermediate e h G N ∧ N ⊆ W ∧ InternalChoice N ∧ z ∈ reals N ∧
        D₀ ∈ w ∧ R ⊆ D₀ ∧ Pseudo w R ∧ BranchReflection N w R ∧
        family w ∈ N ∧ SelectiveOn N w ∧
        ∃ μ : ProbabilityMeasure Law.TablePoint,
          Law.Cube.marginal μ Sum.inl = Law.fair ∧
          (∀ a, μ.map (Law.tableAction a) = μ) ∧
          (∀ C : Listing, ∀ A, ∀ Y ∈ w, Solution μ C A Y) ∧
          ∀ (c : Word ↪ ℕ) (C : Listing), OrbitSearch.Indexed N c μ C →
            ∀ A ∈ reals W, ∀ X ∈ reals W, X ⊆ R → X.Infinite →
              Solution μ C (c ⁻¹' A) X := by
  intro W z hz D₀ hd di
  obtain ⟨a,ha,za,_,N,w,R,mR,m,sub,cn,ad,dw,rs,ps,r⟩ :=
    reflecting_reservoir e h hm hc hg z hz D₀ hd di
  refine ⟨N,w,R,mR,m,sub,cn,ad.includes za,dw,rs,ps,r,ad.added,ad.selective,?_⟩
  obtain ⟨p,hp,hR⟩ := Forcing.free_below ⟨R,ps.1⟩
  have extends_w (Y) (hy : Y ∈ w) : Y ∈ p := by
    by_contra hn
    have hi := Forcing.infinite_mem hp (inter_mem hR (Ultrafilter.compl_mem_iff_notMem.mpr hn))
    exact hi (ps.2 Y hy)
  obtain ⟨μ,hμ,hi,hr⟩ := Law.table_law (v := p) fun _ hx => Forcing.infinite_mem hp hx
  have solves (C : Listing) (A : Mask) (Y) (hy : Y ∈ w) : Solution μ C A Y :=
    Law.Orbit.large_solution hi hr C A (extends_w Y hy)
  refine ⟨μ,hμ,hi,solves,fun c C d _ hA _ hX => ?_⟩
  exact orbit_transfer e h hc hg r m sub d (fun Y hy _ _ => solves C _ Y hy) hA hX

end Idempotent_Ultrafilters.Universe.Collapse
