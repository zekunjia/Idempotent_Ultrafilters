module

public import Idempotent_Ultrafilters.LawRegularCharge
public import Idempotent_Ultrafilters.MassFair

/-!
# Reading prefix laws in positive-event forcing

A finite conjunction of digit events describes a prescribed prefix
exactly, with no assumptions about the independence of the digits.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Mass Track MeasureTheory Set

variable {M : Set V} {H B : V} {d : Space M}

namespace Mass.Space

/-- Finite conjunctions of positive or negative comparisons. -/
theorem constant_all {ι : Type*} (E : ι → V) (ev : ∀ i, E i ∈ d.C)
    (P : ι → Prop) {I : Set ι} (fi : I.Finite) :
    let A := ZFSet.sep (fun x => ∀ i ∈ I, x ∈ E i ↔ P i) d.X
    A ∈ d.C ∧ ∀ G, d.site.GroundGeneric G →
      (d.Hit G (constant A) ↔ ∀ i ∈ I, d.Hit G (constant (E i)) ↔ P i) := by
  induction I,fi using Set.Finite.induction_on with
  | empty =>
    have e : ZFSet.sep (fun x => ∀ i ∈ (∅ : Set ι), x ∈ E i ↔ P i) d.X = d.X := by
      ext
      simp
    exact ⟨e.symm ▸ d.alg.univ,fun G hg => by rw [e]; simp [d.hit_total hg]⟩
  | @insert i I _ _ ih =>
    let A := ZFSet.sep (fun x => ∀ j ∈ I, x ∈ E j ↔ P j) d.X
    obtain ⟨ha,eq⟩ := ih
    by_cases hp : P i
    · have e : ZFSet.sep (fun x => ∀ j ∈ insert i I, x ∈ E j ↔ P j) d.X = A ∩ E i := by
        ext
        simp only [ZFSet.mem_inter,ZFSet.mem_sep,forall_mem_insert,hp,iff_true,A]
        tauto
      have m : constant (A ∩ E i) = meet (constant A) (constant (E i)) := by
        apply congrArg omegaGraph
        funext k
        simp
      refine ⟨e.symm ▸ d.alg.inter A ha _ (ev i),fun G hg => ?_⟩
      rw [e,m,d.hit_meet hg (d.constant_event ha) (d.constant_event (ev i)),eq G hg]
      simp only [forall_mem_insert,hp,iff_true,and_comm]
    · have e : ZFSet.sep (fun x => ∀ j ∈ insert i I, x ∈ E j ↔ P j) d.X = A \ E i := by
        ext
        simp only [ZFSet.mem_sdiff,ZFSet.mem_sep,forall_mem_insert,hp,iff_false,A]
        tauto
      have m : constant (A \ E i) = diff (constant A) (constant (E i)) := by
        apply congrArg omegaGraph
        funext k
        simp
      refine ⟨e.symm ▸ d.alg.diff A ha _ (ev i),fun G hg => ?_⟩
      rw [e,m,d.hit_diff hg (d.constant_event ha) (d.constant_event (ev i)),eq G hg]
      simp only [forall_mem_insert,hp,iff_false,and_comm]

end Mass.Space


namespace Dyadic

theorem reads_weights (mh : H ∈ M) (cx : d.X = world M H)
    (ca : d.C = active M H B) {ν : CantorLaw}
    (hw : ∀ c, d.w (shard M H c) = weight ν c) :
    Realized d (Space.digits M H) (weights ν) := by
  intro n b
  let E (i : Fin n) := bit M (coords M H) (nat i.val)
  have ev (i) : E i ∈ d.C := by
    rw [ca]
    exact bit_supported d.model (coords_mem d.model mh) (nat_coords ..) (nat_coords ..)
  let A := ZFSet.sep (fun x => ∀ i ∈ (Set.univ : Set (Fin n)), x ∈ E i ↔ b i = true) d.X
  obtain ⟨ha,eq⟩ := Space.constant_all E ev (fun i => b i = true) finite_univ
  refine ⟨constant A,d.constant_event ha,?_,fun G hg => ?_⟩
  · obtain ⟨c,_,a⟩ := word_exists b
    have same : A = shard M H c := by
      ext x
      unfold A shard
      rw [ZFSet.mem_sep,ZFSet.mem_sep,cx]
      refine and_congr_right fun mx => ?_
      classical
      have q := a (fun i => Decidable.decide (nat i ∈ x))
      simp only [word,decide_eq_true_eq,funext_iff,front] at q
      rw [q]
      simp only [mem_univ,forall_true_left,E,mem_bit,and_iff_right mx]
      exact forall_congr' fun i => by cases b i <;> simp
    rw [volume_constant,same,hw,weight,weights]
    exact congrArg _ (Set.ext a)
  · simpa only [A,mem_univ,forall_true_left,E,Space.digits] using eq G hg

end Dyadic

end Idempotent_Ultrafilters.Universe
