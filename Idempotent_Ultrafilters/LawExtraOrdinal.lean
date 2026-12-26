module

public import Idempotent_Ultrafilters.LawExtraTransport
public import Idempotent_Ultrafilters.LawExtraCollapse
public import Idempotent_Ultrafilters.RelGenericLaw

/-! # Ordinal reflection for the actual triple-law problem -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open Set MeasureTheory Words ForcingName
open Law.Orbit (Listing Solution)
open Law.Search (Triple)
open scoped Classical

namespace OrbitSearch

/-- A closed presentation of the existence of a symmetric triple law.
Only its finite lookups, not any measure on an uncountable space, will
need a code in the intermediate model. -/
def Records (μ : ProbabilityMeasure Law.TablePoint) (C : Listing) (F : Set Triple) :=
  IsClosed F ∧ ∀ A X, Solution μ C A X ↔ ∃ u, (bits A,bits X,u) ∈ F

theorem records_exist (μ : ProbabilityMeasure Law.TablePoint) (C : Listing) :
    ∃ F, Records μ C F := by
  have : IsProbabilityMeasure (μ.val.map C.observe) := (μ.map C.observe).property
  obtain ⟨F,hF,t⟩ := analytic_of_range
    (Γ := fun A X => Law.Coupled (μ.val.map C.observe) (Law.Paired C.tests A X))
    (Law.analytic_solvable C.measurable_tests _)
  refine ⟨F,hF,fun A X => (Law.Orbit.solution_iff _ _ _).trans ?_⟩
  have k := t (bits A) (bits X)
  change Law.Coupled _ (Law.Paired C.tests (support (bits A)) (support (bits X))) ↔ _ at k
  simpa only [support_bits] using k

/-- Internal availability of one real. No uniform bound on the ranks of
failed searches is imposed. -/
def Indexed (N : Set V) (c : Word ↪ ℕ) (μ : ProbabilityMeasure Law.TablePoint) (C : Listing) :=
  ∃ F, Records μ C F ∧ book c F ∈ reals N

end OrbitSearch

namespace Collapse

open OrbitSearch

variable {M N D : Set V} {K : V} {G : Set (P K)}

theorem orbit_transfer (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {w : Mixed.Family} {R : Set ℕ} (r : BranchReflection N w R)
    (m : Intermediate e h G N) (sub : N ⊆ (site h e.height).ext G)
    {c : Word ↪ ℕ} {μ : ProbabilityMeasure Law.TablePoint} {C : Listing}
    (d : Indexed N c μ C)
    (solve : ∀ Y ∈ w, ∀ A ∈ reals N, Solution μ C (c ⁻¹' A) Y)
    {A X : Set ℕ} (ha : A ∈ reals ((site h e.height).ext G))
    (hx : X ∈ reals ((site h e.height).ext G)) (sx : X ⊆ R) (xi : X.Infinite) :
    Solution μ C (c ⁻¹' A) X := by
  obtain ⟨F,⟨hf,he⟩,hb⟩ := d
  have zf := (site h e.height).generic_extension h hg
  let q : Track.Rule := fun _ _ _ => True
  have qd : Track.Internal N q := by
    intro k n x s hn _ _
    exact (hn.eq hn).congr fun _ _ => by simp [q]
  have ql : Track.Local q := fun _ _ _ _ _ _ _ => Iff.rfl
  have good (Y) (hy : Y ∈ w) (s) (hs : omegaGraph s ∈ N) :
      ∃ u, ∀ n, test c F n Y s u :=
    (viable_iff c F hf Y (markers s)).mpr
      ((he _ _).mp (solve Y hy _ (markers_mem m.zf hs)))
  obtain ⟨u,_,ok⟩ := query_transfer e h hc hg r m.zf (m.base e.height) m.zf.infinity
    qd ql (finite_test c F) (coded c F m.zf hb) (coded c F zf (sub hb))
    (fun Y hy s hs _ _ => good Y hy s hs)
    hx sx xi (signal_mem zf ha) (signal_nat A) (fun _ => trivial)
  apply (he _ _).mpr
  apply (viable_iff c F hf X A).mp
  exact ⟨u,fun n => by simpa only [test,markers_signal] using ok n⟩

end Collapse

end Idempotent_Ultrafilters.Universe
