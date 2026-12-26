module

public import Idempotent_Ultrafilters.MassShiftIso
public import Idempotent_Ultrafilters.MassHit

/-! # Boolean formulas read simultaneously on approximants and generic filters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Set

variable {M : Set V} {d : Space M} {A B U s t : V}

/-- A pointwise predicate on each term of a sequence, with a corresponding
interpretation in every generic filter. We require exact agreement on the
approximants, not just equality off a null set. -/
def Reads (d : Space M) (R : ℕ → V → Prop) (T : Set d.P → Prop) : Prop :=
  ∃ s, d.Event s ∧ (∀ i x, x ∈ readAt s i ↔ x ∈ d.X ∧ R i x) ∧
    ∀ H, d.site.GroundGeneric H → (d.Hit H s ↔ T H)

namespace Reads

variable {R Q : ℕ → V → Prop} {T U : Set d.P → Prop}

theorem atom (hs : d.Event s) :
    d.Reads (fun i x => x ∈ readAt s i) (fun H => d.Hit H s) :=
  ⟨s,hs,fun i _ => (and_iff_right_of_imp (fun h => d.alg.sub _ (hs.2.2.1 i) h)).symm,
    fun _ _ => Iff.rfl⟩

theorem neg (r : d.Reads R T) : d.Reads (fun i x => ¬ R i x) (fun H => ¬ T H) := by
  obtain ⟨s,hs,es,ts⟩ := r
  refine ⟨_,d.compl_event hs,?_,fun H hg => (d.hit_compl hg hs).trans (not_congr (ts H hg))⟩
  intro i x
  rw [readAt_diff,readAt_constant,ZFSet.mem_sdiff,es]
  tauto

theorem conj (r : d.Reads R T) (q : d.Reads Q U) :
    d.Reads (fun i x => R i x ∧ Q i x) (fun H => T H ∧ U H) := by
  obtain ⟨s,hs,es,ts⟩ := r
  obtain ⟨t,ht,et,tt⟩ := q
  refine ⟨_,hs.meet ht,?_,fun H hg =>
    (d.hit_meet hg hs ht).trans (and_congr (ts H hg) (tt H hg))⟩
  intro i x
  rw [readAt_meet,ZFSet.mem_inter,es,et]
  tauto

theorem congr (r : d.Reads R T)
    (e : ∀ i x, x ∈ d.X → (R i x ↔ Q i x))
    (f : ∀ H, d.site.GroundGeneric H → (T H ↔ U H)) : d.Reads Q U := by
  obtain ⟨s,hs,es,ts⟩ := r
  exact ⟨s,hs,fun i x => (es i x).trans (and_congr_right (e i x)),
    fun H hg => (ts H hg).trans (f H hg)⟩

theorem iff (r : d.Reads R T) (q : d.Reads Q U) :
    d.Reads (fun i x => R i x ↔ Q i x) (fun H => T H ↔ U H) := by
  apply ((r.conj q.neg).neg.conj (q.conj r.neg).neg).congr <;> intros <;> tauto

theorem finite {α : Type*} {R : α → ℕ → V → Prop} {T : α → Set d.P → Prop}
    (F : Finset α) (r : ∀ a ∈ F, d.Reads (R a) (T a)) :
    d.Reads (fun i x => ∀ a ∈ F, R a i x) (fun H => ∀ a ∈ F, T a H) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have top := atom (d := d) (s := constant d.X) ⟨constant_mem d.model d.alg.space,
      constant_stream d.model d.alg d.charge d.alg.univ⟩
    apply (top.iff top).congr <;> intros <;> simp
  | @insert a F _ ih =>
    apply ((r a (Finset.mem_insert_self _ _)).conj
      (ih (fun b hb => r b (Finset.mem_insert_of_mem hb)))).congr <;> intros <;> simp

end Reads

end Idempotent_Ultrafilters.Universe.Mass.Space
