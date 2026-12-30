module

public import Idempotent_Ultrafilters.FcIteration
public import Idempotent_Ultrafilters.FcTuple

/-! # Uniform iteration and arbitrary section arities in one degree-two presentation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme

open Chain Programs PRCode.Vocabulary

variable {Γ : Ctx} {H : List (Form [])}

theorem Suite.no_index (s : Suite H) {p : Form (R::Γ)} (a : Elementary p) (g : Grounded Γ) :
    BasicProof (projection :: H) (universal (statement (p.wk (u := N)))) :=
  s.fixed_codes g (elementary_subst a (fun v => .var v.there))

theorem holds_no_index {C : Chain .elementary} (e : Assignment C.tower (R::Γ))
    (i : Thread C.tower N) {p : Form (R::Γ)} (a : Elementary p) :
    C.Holds (Assignment.cons i e) p.wk ↔ C.Holds e p := by
  rw [Form.wk,holds_subst]
  exact Agree.form (fun _ => rfl) a

theorem Suite.mono (s : Suite H) {K : List (Form [])} (i : H ⊆ K) : Suite K := by
  have add (p : Form []) : p :: H ⊆ p :: K :=
    fun _ m => List.mem_cons.mpr ((List.mem_cons.mp m).imp id (@i _))
  exact ⟨fun {_} g {_} a => (s.fixed_codes g a).mono (add _),
    s.trees.mono (add _),s.queries.mono (add _)⟩

/-- All arities and all row updates use the same finite library as the
filter laws and the six comparisons. Projection is required only for the
fixed-code assertions, compositional truth for the update assertion. -/
theorem with_iteration :
    ∃ heads extra, let H := presentation machines heads extra
      Calibration.Comparison H ∧ BasicProof H filterSentence ∧ Suite H ∧
      (∀ {Γ}, Grounded Γ → ∀ {k} {p : Form (slots k (R::Γ))}, Elementary p →
        BasicProof (projection :: H) (universal (statement (reduce k p)))) ∧
      (∀ {Γ}, Grounded Γ → ∀ {p : Form (R::Γ)}, Elementary p →
        BasicProof (projection :: H) (universal (statement (p.wk (u := N))))) ∧
      (∀ {Γ}, Grounded Γ → ∀ {p : Form (N::R::R::Γ)}, Elementary p →
        BasicProof (truthSets :: H) (universal (Row.statement p))) := by
  obtain ⟨a,b,m,f,s⟩ := joint
  obtain ⟨c,d,q⟩ := Row.iteration
  let K := presentation machines (a ++ c) (b ++ d)
  have i : presentation machines a b ⊆ K :=
    presentation_mono (List.subset_append_left _ _) (List.subset_append_left _ _)
  have j : presentation machines c d ⊆ K :=
    presentation_mono (List.subset_append_right _ _) (List.subset_append_right _ _)
  have t := s.mono i
  refine ⟨_,_,m.extend i (presentation_scheme _ _ _),f.mono i,t,
    fun {_} g {_ _} h => t.tuple_codes h g,fun {_} g {_} h => t.no_index h g,?_⟩
  intro Γ g p h
  exact (q g h).mono fun _ z => List.mem_cons.mpr ((List.mem_cons.mp z).imp id (@j _))

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme
