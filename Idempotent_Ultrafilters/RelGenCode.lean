module

public import Idempotent_Ultrafilters.RelGenCodeRule
public import Idempotent_Ultrafilters.RelClosure

/-!
# An internal set of all generated ultrafilters

The internal limit rule uses a single graph for the entire sequence,
but no sequence of derivations is required. Its derivable conclusions
are exactly the codes of generated ultrafilters. They are bounded by
the model's power set of its set of reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName GenCode

variable {M : Set V} {p u : Mixed.Family} {x : V}

theorem Generated.derivable (hg : Generated M p u) (h : TransitiveZF M) :
    Derivable M (Rule M p) (family u) := by
  induction hg with
  | principal n =>
    have hu := point_uf h n
    apply Derivable.derive hu.internal h.empty
    · refine ⟨⟨_,rfl,hu⟩,.inl ⟨rfl,?_⟩⟩
      rintro ⟨v,ev,hv⟩
      have e := family_inj ev
      subst v
      exact hv.free n (point_self h n)
    · simp
  | @limit r f hr hf hl _ ih =>
    apply Derivable.derive hr.internal (Fusion.range_mem h hf)
    · refine ⟨⟨_,rfl,hr⟩,.inr ⟨_,hf,⟨_,rfl,rfl⟩,?_⟩⟩
      intro A ha
      simpa only [trace_range,mem_family] using hl A ha
    · intro z hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
      exact ih i

theorem GenCode.of_derivable (hd : Derivable M (Rule M p) x) :
    ∃ u, family u = x ∧ Generated M p u := by
  induction hd with
  | @derive x y _ _ hr _ ih =>
    obtain ⟨⟨r,rfl,hu⟩,rule⟩ := hr
    refine ⟨r,rfl,?_⟩
    rcases rule with ⟨_,hn⟩|⟨g,hg,⟨s,rfl,rfl⟩,hl⟩
    · obtain ⟨n,rfl⟩ := hu.of_not_free fun e => hn ⟨_,rfl,e⟩
      exact Generated.principal n
    · choose f ef hf using fun i => ih (s i) (ZFSet.mem_range.mpr ⟨i,rfl⟩)
      have eq : (fun i => family (f i)) = s := funext ef
      refine Generated.limit hu (f := f) (by unfold Seq; rwa [eq]) ?_ hf
      intro A ha
      simpa only [trace_range,← eq,mem_family] using hl A ha

theorem generated_set (h : TransitiveZF M) (wp : family p ∈ M) :
    ∃ E ∈ M, ∀ x, x ∈ E ↔ ∃ u, family u = x ∧ Generated M p u := by
  obtain ⟨D,hd,ed⟩ := h.power _ (reals_mem h)
  have hr : Definable M fun v : Env 2 => Rule M p (v 0) (v 1) :=
    rule_def h wp (first M 1) (Term.var M 1)
  obtain ⟨E,he,ee⟩ := derivable_set h hr hd
  refine ⟨E,he,fun x => ?_⟩
  rw [ee]
  constructor
  · exact fun e => of_derivable e.2
  · rintro ⟨u,rfl,hg⟩
    have hu := hg.uf h
    exact ⟨(ed _).mpr ⟨hu.internal,family_sub.mpr hu.subset⟩,hg.derivable h⟩

theorem generated_mem (h : TransitiveZF M) (wp : family p ∈ M) :
    ∃ E ∈ M, ∀ u : Mixed.Family, family u ∈ E ↔ Generated M p u := by
  obtain ⟨E,he,ee⟩ := generated_set h wp
  refine ⟨E,he,fun u => ?_⟩
  simp only [ee,family_inj.eq_iff,exists_eq_left]

end Idempotent_Ultrafilters.Universe.Rel
