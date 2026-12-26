module

public import Idempotent_Ultrafilters.RelativeLBounds

/-! # Uniform selection of ordinal witnesses without internal choice -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Hierarchy

variable {M : Set V}

/-- Select the least ordinal witness at each ordinal argument. On
non-ordinals the requirement is vacuous, so its least solution is zero.
Uniqueness, rather than an internal choice principle, defines the map. -/
theorem ordinal_map (h : TransitiveZF M) {P : V → V → Prop}
    (d : ∀ {k : ℕ} {x y : Env k → V}, Term M x → Term M y →
      Definable M fun v => P (x v) (y v))
    (ex : ∀ a ∈ M, a.IsOrdinal → ∃ b ∈ M, b.IsOrdinal ∧ P a b) :
    ∃ f : V → V, Endomap M f ∧ ∀ a ∈ M, a.IsOrdinal → (f a).IsOrdinal ∧ P a (f a) := by
  classical
  let Q (a b : V) := b.IsOrdinal ∧ (a.IsOrdinal → P a b)
  let L (a b : V) := Q a b ∧ ∀ z ∈ b, ¬ Q a z
  have qdef {k : ℕ} {x y : Env k → V} (tx : Term M x) (ty : Term M y) :
      Definable M (fun v => Q (x v) (y v)) :=
    (ordinal_def h ty).and ((ordinal_def h tx).imp (d tx ty))
  have ldef {k : ℕ} {x y : Env k → V} (tx : Term M x) (ty : Term M y) :
      Definable M (fun v => L (x v) (y v)) := by
    unfold L
    apply (qdef tx ty).and
    apply Tower.ball h ty
    exact (qdef tx.weaken (first M k)).neg
  have least (a : V) (ma : a ∈ M) : ∃ b ∈ M, L a b := by
    have ne : {b : V | b ∈ M ∧ Q a b}.Nonempty := by
      by_cases oa : a.IsOrdinal
      · obtain ⟨b,mb,ob,hp⟩ := ex a ma oa
        exact ⟨b,mb,ob,fun _ => hp⟩
      · exact ⟨∅,h.empty,ZFSet.isOrdinal_empty,fun ho => (oa ho).elim⟩
    obtain ⟨b,⟨mb,hq⟩,mn⟩ := ZFSet.mem_wf.has_min _ ne
    exact ⟨b,mb,hq,fun z hz q => mn z ⟨h.transitive mb hz,q⟩ hz⟩
  have uniq {a b c : V} (hb : L a b) (hc : L a c) : b = c := by
    rcases hb.1.1.mem_trichotomous hc.1.1 with e | e | e
    · exact (hc.2 b e hb.1).elim
    · exact e
    · exact (hb.2 c e hc.1).elim
  let f (a : V) := if ma : a ∈ M then (least a ma).choose else ∅
  have spec (a : V) (ma : a ∈ M) : f a ∈ M ∧ L a (f a) := by
    rw [show f a = _ from dite_eq_left ma]
    exact (least a ma).choose_spec
  refine ⟨f,?_,fun a ma oa => ⟨(spec a ma).2.1.1,(spec a ma).2.1.2 oa⟩⟩
  intro k x tx
  apply Term.of_graph (fun v hv => (spec _ (tx.closed v hv)).1)
  apply (ldef tx.weaken (first M k)).congr
  intro v hv
  have hl := (spec _ (tx.weaken.closed v hv)).2
  exact ⟨fun e => uniq e hl,fun e => e.symm ▸ hl⟩

end Idempotent_Ultrafilters.Universe.RelativeL
