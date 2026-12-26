module

public import Idempotent_Ultrafilters.MathiasHereditaryBase
public import Idempotent_Ultrafilters.GalvinFusion

/-!
# Initial Mathias fusion

For each stem, either some condition with that stem contains the
entire remaining tail, or every reservoir with that stem has finite
intersection with the fused set. No density is needed for this step.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V} {D : V}

private theorem reservoir_test (h : TransitiveZF M) (hd : D ∈ M) {k : ℕ}
    {u : Env k → Set ℕ} (hu : RealTerm M u) (R : Env k → Set ℕ → Prop)
    (hr : Definable M (fun v : Env (k+1) => R (drop v) (asReal (v 0)))) :
    Definable M fun v => ∃ q : Condition M, code q ∈ D ∧ q.s = u v ∧ R v q.A := by
  have test : Definable M fun v => ∃ B ∈ reals M, Valid (u v) B ∧
      ZFSet.pair (real (u v)) (real B) ∈ D ∧ R v B := by
    apply exReal h
    have b := (first M k).toReal h
    exact (valid_def h hu.weaken b).and (((Term.param hd).relation hu.weaken b h).and hr)
  apply test.congr
  intro v _
  constructor
  · rintro ⟨B,hB,hv,hq,ht⟩
    exact ⟨⟨_,hv.1,B,hB,hv.2.1,hv.2.2⟩,hq,rfl,ht⟩
  · rintro ⟨q,hq,es,ht⟩
    refine ⟨q.A,q.mem,?_,?_,ht⟩
    · rw [← es]
      exact ⟨q.fin,q.inf,q.lt⟩
    · rw [← es]
      exact hq

theorem fuse (h : TransitiveZF M) (hc : DependentChoice M) {D : V} (hd : D ∈ M)
    (p : Condition M) {t : Set ℕ} (ht : t ⊆ p.s) :
    ∃ Z ∈ reals M, Z ⊆ p.A ∧ Z.Infinite ∧ ∀ s : Set ℕ, s.Finite → s ⊆ Z →
      t ∪ s ∈ witnesses M D Z ∨
        ∀ q : Condition M, code q ∈ D → q.s = t ∪ s → (q.A ∩ Z).Finite := by
  let Q (s B : Set ℕ) :=
    (∃ q : Condition M, code q ∈ D ∧ q.s = t ∪ s ∧ B ⊆ q.A) ∨
    ¬ ∃ q : Condition M, code q ∈ D ∧ q.s = t ∪ s ∧ (q.A ∩ B).Infinite
  have defn {k : ℕ} {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) :
      Definable M fun v => Q (a v) (b v) := by
    have hu := Ramp.join h (a := fun _ => t) (Term.param (Two.finite_real h (p.fin.subset ht))) ha
    have r := (first M k).toReal h
    exact (reservoir_test h hd hu (fun v A => b v ⊆ A) (subsetReal h hb.weaken r)).or
      (reservoir_test h hd hu (fun v A => (A ∩ b v).Infinite)
        (infinite_def h (interReal h r hb.weaken))).neg
  have mono : ∀ s ∈ reals M, s.Finite → ∀ B ∈ reals M, B.Infinite → Q s B →
      ∀ C ∈ reals M, C ⊆ B → C.Infinite → Q s C := by
    rintro s _ _ B _ _ (⟨q,hq,eq,ba⟩ | he) C _ cb _
    · exact Or.inl ⟨q,hq,eq,cb.trans ba⟩
    · right
      rintro ⟨q,hq,eq,hi⟩
      exact he ⟨q,hq,eq,hi.mono (show q.A ∩ C ⊆ q.A ∩ B from fun _ hj => ⟨hj.1,cb hj.2⟩)⟩
  have dense : ∀ s ∈ reals M, s.Finite → ∀ B ∈ reals M, B.Infinite →
      ∃ C ∈ reals M, C ⊆ B ∧ C.Infinite ∧ Q s C := by
    intro s _ _ B hb hi
    by_cases he : ∃ q : Condition M, code q ∈ D ∧ q.s = t ∪ s ∧ (q.A ∩ B).Infinite
    · obtain ⟨q,hq,eq,inf⟩ := he
      exact ⟨_,inter_mem_reals h q.mem hb,inter_subset_right,inf,Or.inl ⟨q,hq,eq,inter_subset_left⟩⟩
    · exact ⟨B,hb,Subset.rfl,hi,Or.inr he⟩
  obtain ⟨Z,hz,sub,zi,all⟩ := stem_fusion h hc Q defn mono dense p.mem p.inf
  refine ⟨Z,hz,sub,zi,?_⟩
  intro s fs sz
  obtain ⟨B,_,_,choice,tail⟩ := all s fs sz
  rcases choice with ⟨q,hq,eq,ba⟩ | he
  · left
    exact ⟨Two.finite_real h ((p.fin.subset ht).union fs),q,hq,eq,
      fun j hj above => ba (tail j hj (fun i hi => above i (Or.inr hi)))⟩
  · right
    intro q hq eq
    by_contra inf
    obtain ⟨n,hn⟩ := fs.bddAbove
    apply he
    refine ⟨q,hq,eq,?_⟩
    have hi : (q.A ∩ Z).Infinite := inf
    apply (hi.sdiff (finite_Iic n)).mono
    intro j hj
    exact ⟨hj.1.1,tail _ hj.1.2 (fun _ hmem => lt_of_le_of_lt (hn hmem) (lt_of_not_ge hj.2))⟩

end Idempotent_Ultrafilters.Universe.Mathias
