module

public import Idempotent_Ultrafilters.LawInternalWitness

/-! # Restricting a projected sample test by a coded Gδ region -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName Set Words Track Rel.Profile.Tag Joint

/-- The extra test reads just the sample bits of the paired input. The
certificate length can be chosen large enough for both tests at each stage. -/
theorem PositiveCode.inter_region {W : Set V} {K : Set Law.Sample} {r : Set ℕ}
    (p : PositiveCode W K) (h : TransitiveZF W) (mr : r ∈ reals W) :
    PositiveCode W (K ∩ region r) := by
  obtain ⟨s,ms,proj⟩ := p
  let F (n j : ℕ) (u : Set ℕ) := Accept s n j u ∧ Accept r n j (left u)
  have code : ∃ q ∈ reals W, ∀ u, GCode q u ↔ ∀ n, ∃ j, F n j u := by
    apply gcode_of_local h (R := Limit) _ (limit_def h)
    · exact fun n j => ⟨_,Nat.lt_succ_self _⟩
    · intro n j b l u v a
      unfold Limit Joint.tag at l
      have agree {t x y : Set ℕ} (e : ∀ i < j, i ∈ x ↔ i ∈ y) :
          Accept t n j x ↔ Accept t n j y := by
        apply exists_congr
        intro c
        apply and_congr_right
        intro _
        apply and_congr_right
        intro d
        exact forall_congr' fun i => forall_congr' fun hi =>
          iff_congr (e i (lt_of_lt_of_le hi d)) Iff.rfl
      exact and_congr (agree fun i hi => a i (by omega))
        (agree fun i hi => a (i+i) (by omega))
    exact fun mn mj mu => (accept_def h ms mn mj mu).and (accept_def h mr mn mj (left_term h mu))
  obtain ⟨q,mq,test⟩ := code
  have eq (u : Set ℕ) : GCode q u ↔ GCode s u ∧ GCode r (left u) := by
    rw [test]
    constructor
    · intro v
      constructor
      · intro n
        obtain ⟨_,⟨c,m,_,e⟩,_⟩ := v n
        exact ⟨c,m,e⟩
      intro n
      obtain ⟨_,_,c,m,_,e⟩ := v n
      exact ⟨c,m,e⟩
    rintro ⟨x,y⟩ n
    obtain ⟨c,m,e⟩ := x n
    obtain ⟨d,t,a⟩ := y n
    exact ⟨max (size c) (size d),⟨c,m,le_max_left _ _,e⟩,d,t,le_max_right _ _,a⟩
  refine ⟨q,mq,fun z => ?_⟩
  rw [mem_inter_iff,proj]
  simp only [eq,left_zip,exists_and_right,region,mem_ofPred_eq]

end Idempotent_Ultrafilters.Universe.Sample
