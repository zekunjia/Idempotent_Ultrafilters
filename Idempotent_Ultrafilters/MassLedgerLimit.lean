module

public import Idempotent_Ultrafilters.MassLedgerLimitSwap
public import Idempotent_Ultrafilters.LawSymmetricLimit
public import Idempotent_Ultrafilters.RawFullChoice

/-! # Traceable symmetric couplings of a recurrent signal law -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Sample.MenuTable
open scoped Topology Classical

variable {N : Set V} {B : V} {v : Mixed.Family} {R X A : Set ℕ}

set_option synthInstance.maxSize 512

section

variable (h : TransitiveZF N) (q : Syntax N B) (μ : ProbabilityMeasure (Signals N B))
  (stationary : Stationary h μ) (c : Word ≃ ℕ) (s : ℕ → Member B)

include stationary in
theorem translated_fits {P : V} {u : ℕ → ℕ} (b : Book (μ.map q.board) P)
    {g : V} (hg : g ∈ masks N) {l : ℕ}
    (ok : FitsAt P X (mark (fun i => (s i).val) A) u l g) :
    let π := translated h q μ c s g
    π.map Prod.fst = ((μ.map q.board).map (side (origin h))).map (scan c.toEmbedding s) ∧
    π.map Prod.snd = ((μ.map q.board).map (side (origin h))).map (scan c.toEmbedding s) ∧
    (∀ i, c i < l → ∀ᵐ z ∂π.toMeasure, z ∈ atMask (c ⁻¹' A) i) ∧
    ∀ k < l, 1 - 1 / ((k : ℝ) + 1) ≤ π.toMeasure.real (demand X k (u k)) := by
  obtain ⟨J,rfl⟩ := subset_omega_iff.mp (mem_masks.mp hg).2
  have mj : J ∈ reals N := (mem_masks.mp hg).1
  have eq : pick h (real J) = shift mj := dite_eq_left hg
  unfold translated
  rw [eq]
  exact fixed_pair h b (q.same h μ stationary) (q.shifts h μ)
    (s := s) (c := c.toEmbedding) (A := A) (u := u) (X := X) (l := l) mj ok

include stationary in
theorem translated_limit {P : V} {u : ℕ → ℕ} (b : Book (μ.map q.board) P)
    {p : Ultrafilter V} (ev : ∀ᶠ g in p, g ∈ masks N)
    (ok : ∀ l, ∀ᶠ g in p, FitsAt P X (mark (fun i => (s i).val) A) u l g) :
    ∃ π, Tendsto (translated h q μ c s) p.toFilter (𝓝 π) ∧
      Fulfilled (((μ.map q.board).map (side (origin h))).map (scan c.toEmbedding s))
        (c ⁻¹' A) X u π ∧ π.map Prod.swap = π := by
  let f := translated h q μ c s
  obtain ⟨π,_,t⟩ := isCompact_univ.ultrafilter_le_nhds' (p.map f) univ_mem
  have ht : Tendsto f p.toFilter (𝓝 π) := t
  refine ⟨π,ht,Fulfilled.limit ht ?_ ?_ ?_ ?_,?_⟩
  · filter_upwards [ev,ok 0] with g hg fg
    exact (translated_fits h q μ stationary c s b hg fg).1
  · filter_upwards [ev,ok 0] with g hg fg
    exact (translated_fits h q μ stationary c s b hg fg).2.1
  · intro i
    filter_upwards [ev,ok (c i + 1)] with g hg fg
    exact (translated_fits h q μ stationary c s b hg fg).2.2.1 i (Nat.lt_succ_self _)
  · intro k
    filter_upwards [ev,ok (k+1)] with g hg fg
    exact (translated_fits h q μ stationary c s b hg fg).2.2.2 k (Nat.lt_succ_self _)
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous f π ht continuous_swap)
      (ht.congr' (.of_forall fun g => (swap_translated h q μ stationary c s g).symm))

end

open Collapse

/-- The bounds and the trace are obtained by internal searches; the common
limit is taken over the same filter for every observation of the pair. -/
theorem limit {M D : Set V} {K : V} {G : Set (P K)} {Paid : V → ℕ → Prop}
    (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (r : BranchReflection N v R) (m : Intermediate e h G N)
    (inc : N ⊆ (site h e.height).ext G) (free : Mixed.FreeOn (reals N) v)
    (mb : B ∈ N) (q : Syntax N B) (μ : ProbabilityMeasure (Signals N B))
    (stationary : Stationary m.zf μ) (recur : q.Recurs μ v)
    (comps : Comparisons (μ.map q.board) Paid) (c : Word ≃ ℕ) (s : ℕ → Member B)
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (ha : A ∈ reals ((site h e.height).ext G)) (hx : X ∈ reals ((site h e.height).ext G))
    (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ p : Ultrafilter V, ∃ π u, Trace ((site h e.height).ext G) p.toFilter ∧
      (∀ᶠ g in p, g ∈ masks N) ∧ Tendsto (translated m.zf q μ c s) p.toFilter (𝓝 π) ∧
      Fulfilled (((μ.map q.board).map (side (origin m.zf))).map (scan c.toEmbedding s))
        (c ⁻¹' A) X u π ∧ π.map Prod.swap = π := by
  have hw := (site h e.height).generic_extension h hg
  have cw := (site h e.height).full_choice h hg.1 hw hc
  obtain ⟨P,b⟩ := book_exists m.zf mb comps
  obtain ⟨u,mu,ok⟩ := reflect_checks e h hc hg r m inc mb b.inside
    (fun _ hy _ mt ht => ground m.zf mb (q.recurrent μ recur) b hy (free.subset hy) mt ht)
    ms (fun i => (s i).property) ha hx sx xi
  obtain ⟨p,tr,ev,fit⟩ := shift_trace hw cw (inc (masks_mem m.zf)) (inc b.inside)
    hx (mark_mem hw ms ha) mu ok
  obtain ⟨π,t,f,swap⟩ := translated_limit m.zf q μ stationary c s b ev fit
  exact ⟨p,π,u,tr,ev,t,f,swap⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
