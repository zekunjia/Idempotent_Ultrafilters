module

public import Idempotent_Ultrafilters.CollapseIntermediate

/-! # Traces of formulas over small intermediate models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M N D : Set V} {K : V} {e : InaccessibleCut M D K} {h : TransitiveZF M}
  {G : Set (P K)}

theorem Intermediate.countable (m : Intermediate e h G N) (hm : M.Countable) :
    N.Countable := by
  obtain ⟨b,hb,s⟩ := m.below
  have ct : ((site h (h.transitive e.height hb)).ext (trace b G)).Countable :=
    ((site h (h.transitive e.height hb)).names_countable hm).image _
  exact ct.mono s

/-- The trace of a definable family in the full collapse is a set of
the intermediate model whenever the parameter belongs to that model. -/
theorem Intermediate.formula_trace (m : Intermediate e h G N) (hm : M.Countable)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {x : V} (hx : x ∈ N) (φ : Formula 2) :
    family {A ∈ reals N | φ.sat ((site h e.height).ext G) (args x (real A))} ∈ N := by
  obtain ⟨_,_,_,hd,_,_,J,hJ,eJ⟩ := m.tail hc hg
  rw [← eJ]
  exact (site m.zf (m.base hd)).weak_trace m.zf (m.countable hm)
    (site_homogeneous m.zf (m.base hd)) hJ hx φ

/-- For parameters in an intermediate model, collapse possibility over that
model is equivalent to truth in the original full collapse. -/
theorem Intermediate.transfer (m : Intermediate e h G N) (hm : M.Countable)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (φ : Formula 2) {x y : V} (hx : x ∈ N) (hy : y ∈ N) :
    possible N K φ x y ↔ φ.sat ((site h e.height).ext G) (args x y) := by
  have sn := m.countable hm
  obtain ⟨b,hb,d,hd,eu,ed,J,hJ,eJ⟩ := m.tail hc hg
  obtain ⟨L,hL,_⟩ := (site m.zf (m.base e.height)).generic_exists m.zf sn
    ((decode K).symm (start K))
  obtain ⟨R,hR,eR⟩ := replace_prefix e h hc m.base m.zf hb hd eu ed hL
  rw [possible_iff m.zf sn (m.base e.height) hL φ hx hy,← eR,← eJ]
  exact (site m.zf (m.base hd)).weak_truth m.zf sn (site_homogeneous m.zf (m.base hd)) hR hJ φ
    (a := args x y) (Definable.cons_mem hy (fun _ => hx))

end Idempotent_Ultrafilters.Universe.Collapse
