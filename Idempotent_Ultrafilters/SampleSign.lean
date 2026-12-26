module

public import Idempotent_Ultrafilters.SampleDecide
public import Idempotent_Ultrafilters.CollapseProfiles

/-! # Forcing a sign for all realizations of a sample name -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Set

variable {M N D : Set V} {K a b : V} {G : Set (P K)}

open Law

variable {e : InaccessibleCut M D K} {h : TransitiveZF M}
    {I : Type} [Preorder I] {S : Site N I} {J : Mixed.Family}

/-- The signs are ground-coded conditions. They apply to any later
interpretation of the name whose generic labels are in the collapse. -/
theorem Intermediate.signs (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {C : V} (mc : C ∈ D) (small : S.carrier ⊆ C)
    {x : V} (mx : x ∈ N) (φ : Formula 2)
    (he : ∀ z ∈ (site h e.height).ext G,
      z ∈ family J ↔ φ.sat ((site h e.height).ext G) (args x z))
    {u : V} (mu : u ∈ N) :
    let W := (site h e.height).ext G
    ∃ L : Bool → V, (∀ b, L b ∈ N) ∧ ∀ H, S.GroundGeneric H → S.labels H ∈ W →
      ∀ w, family w ∈ S.ext H → ∀ A ∈ reals (S.ext H),
      S.value H u = ZFSet.pair (family w) (real A) →
      ∀ b, (∃ p ∈ H, S.code p ∈ L b) ↔
        ((∃ X ∈ reals W, Pseudo w X ∧ Cylinder J A X) ↔ b = true) := by
  intro W
  have mo := models e h hc hg
  obtain ⟨y,my,ψ,hψ⟩ := reader_pair_formula mo.outer m.zf (m.sub hg) mx φ he
  obtain ⟨χ,hχ⟩ := possible_formula ψ
  obtain ⟨L,ml,el⟩ := S.sign_sets m.zf χ (m.base e.height) my mu
  refine ⟨L,ml,?_⟩
  intro H hh hw w mw A ma eu b
  have ex := m.extend hc hg S mc small hh hw
  have sub := ex.sub hg
  have t := S.includes m.zf hh.1 my
  have v := ordered_mem ex.zf mw ma
  rw [el H hh b,eu,hχ _ ex.zf K (ex.base e.height) y t _ v,ex.transfer hm hc hg ψ t v,
    hψ w (sub mw) A (sub ma)]

end Idempotent_Ultrafilters.Universe.Collapse
