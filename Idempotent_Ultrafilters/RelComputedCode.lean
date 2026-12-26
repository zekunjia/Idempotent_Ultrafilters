module

public import Idempotent_Ultrafilters.RelComputed
public import Idempotent_Ultrafilters.RelGenCode

/-!
# Internal coding of computed tests

The leaf rule requires only a finitary increasing test. The internal
node rule compares the test with the limit of its rows on every real
of the model. Neither rule requires the computed test to be an ultrafilter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName

variable {M : Set V} {p u : Mixed.Family} {x : V} {f : ℕ → Mixed.Family}

namespace Computed

open GenCode FilterTest

def Rule (M : Set V) (p : Mixed.Family) (x y : V) :=
  family (members x) = x ∧
    ((y = ∅ ∧ Finitary M (members x) ∧ Increasing M (members x)) ∨
      ∃ g ∈ M, Rows y g ∧ ∀ A ∈ reals M, real A ∈ x ↔ trace y g A ∈ p)

theorem rule_def (h : TransitiveZF M) (wp : family p ∈ M)
    {k : ℕ} {x y : Env k → V} (hx : Term M x) (hy : Term M y) :
    Definable M fun v => Rule M p (x v) (y v) := by
  have inc : Definable M (fun v => Increasing M (members (x v))) := by
    apply (upward h hx).congr
    intro v _
    exact ⟨fun e A hA B hB sub a => e A hA B hB a sub,
      fun e A hA B hB a sub => e A hA B hB sub a⟩
  unfold Rule
  apply (code h hx).and
  apply ((hy.eq (Term.param h.empty)).and ((finitary_def h hx).and inc)).or
  apply Hierarchy.exValue
  apply (rows_def h hy.weaken (first M k)).and
  apply FilterTest.forallReal h
  have a := (first M (k+1)).toReal h
  have t := trace_term h hy.weaken.weaken (first M k).weaken a
  exact (a.mem hx.weaken.weaken).iff ((t.mem (Term.param wp)).congr fun _ _ => mem_family)

theorem derivable (hg : Computed M p u) (h : TransitiveZF M) :
    Derivable M (Rule M p) (family u) := by
  induction hg with
  | leaf hr ht hm =>
    apply Derivable.derive hr h.empty
    · unfold Rule
      rw [members_family]
      exact ⟨rfl,.inl ⟨rfl,ht,hm⟩⟩
    · simp
  | @node r f hr hf hl _ ih =>
    apply Derivable.derive hr (Fusion.range_mem h hf)
    · refine ⟨by rw [members_family],.inr ⟨_,hf,⟨_,rfl,rfl⟩,?_⟩⟩
      intro A ha
      simpa only [trace_range,mem_family] using hl A ha
    · intro z hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
      exact ih i

theorem of_derivable (hd : Derivable M (Rule M p) x) :
    ∃ u, family u = x ∧ Computed M p u := by
  induction hd with
  | @derive x y hx _ hr _ ih =>
    obtain ⟨he,rule⟩ := hr
    refine ⟨members x,he,?_⟩
    have hm : family (members x) ∈ M := he.symm ▸ hx
    rcases rule with ⟨_,ht,hi⟩|⟨g,hg,⟨s,rfl,rfl⟩,hl⟩
    · exact leaf hm ht hi
    · choose f ef hf using fun i => ih (s i) (ZFSet.mem_range.mpr ⟨i,rfl⟩)
      have eq : (fun i => family (f i)) = s := funext ef
      refine node hm (f := f) (by unfold Seq; rwa [eq]) ?_ hf
      intro A ha
      change real A ∈ x ↔ _
      simpa only [trace_range,← eq,mem_family] using hl A ha

end Computed

theorem computed_set (h : TransitiveZF M) (wp : family p ∈ M) :
    ∃ E ∈ M, ∀ x, x ∈ E ↔ ∃ u, family u = x ∧ Computed M p u := by
  obtain ⟨D,hd,ed⟩ := h.power _ (reals_mem h)
  have hr : Definable M fun v : Env 2 => Computed.Rule M p (v 0) (v 1) :=
    Computed.rule_def h wp (first M 1) (Term.var M 1)
  obtain ⟨E,he,ee⟩ := derivable_set h hr hd
  refine ⟨E,he,fun x => ?_⟩
  rw [ee]
  constructor
  · exact fun e => Computed.of_derivable e.2
  · rintro ⟨u,rfl,hg⟩
    exact ⟨(ed _).mpr ⟨hg.internal,family_sub.mpr (domain h hg.internal)⟩,hg.derivable h⟩

theorem computed_mem (h : TransitiveZF M) (wp : family p ∈ M) :
    ∃ E ∈ M, ∀ u : Mixed.Family, family u ∈ E ↔ Computed M p u := by
  obtain ⟨E,he,ee⟩ := computed_set h wp
  refine ⟨E,he,fun u => ?_⟩
  simp only [ee,family_inj.eq_iff,exists_eq_left]

theorem Seq.computed_mem (hf : Seq M f) (h : TransitiveZF M) (wp : family p ∈ M) :
    {i | Computed M p (f i)} ∈ reals M := by
  obtain ⟨E,he,ee⟩ := Rel.computed_mem h wp
  have d := ((hf.term h ((first M 0).num h)).mem (Term.param he)).congr
    (Q := fun v => Computed M p (f (num (v 0)))) fun _ _ => ee _
  exact (realAbstraction h (fun _ : Env 0 => fun i => Computed M p (f i)) d).closed
    Fin.elim0 (fun i => Fin.elim0 i)

end Idempotent_Ultrafilters.Universe.Rel
