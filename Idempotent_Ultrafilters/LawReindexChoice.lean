module

public import Idempotent_Ultrafilters.LawReindexExpress

/-! # Choosing instruction witnesses inside the ground universe

The target event sequence is internal, but its visible representatives
may be external. The search in the ground therefore uses the two raw
refinement comparisons, not the representatives themselves.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express

open ForcingName Set MeasureTheory Filter Circuit

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {d : System N W v R}

private theorem equivalent {a b : V} {P : Set (Sheet d.B)}
    (s : d.stage.Event a) (t : d.Meaning b P)
    (ab : d.stage.site.refines a b) (ba : d.stage.site.refines b a) :
    d.Meaning a P := by
  obtain ⟨Q,q⟩ := d.visible s
  have u := q.meaning
  refine u.congr (eventuallySubset_antisymm_iff.mpr ⟨?_,?_⟩)
  · exact u.below t ((below_iff d.model d.stage.alg d.charge s.2 t.event.2).mpr ab)
  exact t.below u ((below_iff d.model d.stage.alg d.charge t.event.2 s.2).mpr ba)

theorem choose {x : ℕ → V} (mx : omegaGraph x ∈ N) {P : ℕ → Set (Sheet d.B)}
    (m : ∀ i, d.Meaning (x i) (P i)) (a : ∀ i, d.Express (P i)) :
    ∃ (f : ℕ → Program N) (k : ℕ → ℕ), omegaGraph (fun i => (f i).raw) ∈ N ∧
      MapCode N k ∧ ∀ i, d.Meaning (readAt ((f i).values d) (k i)) (P i) := by
  obtain ⟨A,ma,_,mem⟩ := Program.library d.model
  let t (i : ℕ) (z : V) := leftPart z ∈ A ∧
    ∃ b ∈ N, Circuit.Solves d (leftPart z) b ∧
      d.stage.site.refines (readAt b (num (rightPart z))) (x i) ∧
      d.stage.site.refines (x i) (readAt b (num (rightPart z)))
  have test : Definable N fun y : Env 2 => t (num (y 0)) (y 1) := by
    unfold t
    have z := Term.var N (1 : Fin 2)
    apply ((z.leftPart d.model).mem (Term.param ma)).and
    apply Hierarchy.exValue
    have b := first N 2
    have u := b.readAt ((z.weaken.rightPart d.model).num d.model) d.model
    have y := Diagonal.term d.model mx ((first N 1).num d.model).lift
    exact (Circuit.solves_def d (z.weaken.leftPart d.model) b).and
      ((d.stage.site.test u y).and (d.stage.site.test y u))
  have ex (i) : ∃ z ∈ N, t i z := by
    obtain ⟨p,k,g⟩ := a i
    have u := m i
    refine ⟨_,ordered_mem d.model p.inside (nat_mem_model d.model k),?_⟩
    simp only [t,leftPart_pair,rightPart_pair,num_nat]
    refine ⟨(mem p.raw).mpr ⟨p,rfl⟩,_,p.values_mem d,p.result d,?_,?_⟩
    · exact (below_iff d.model d.stage.alg d.charge g.event.2 u.event.2).mp
        (g.of_ae_subset u (Eventually.of_forall fun _ => id))
    exact (below_iff d.model d.stage.alg d.charge u.event.2 g.event.2).mp
      (u.of_ae_subset g (Eventually.of_forall fun _ => id))
  obtain ⟨b,mb,q⟩ := choose_sequence d.model (d.choice.dependentChoice d.model) test ex
  choose f e using fun i => (mem _).mp (q i).1
  let k := fun i => num (rightPart (b i))
  refine ⟨f,k,?_,?_,fun i => ?_⟩
  · simp only [e]
    exact Track.firsts_mem d.model mb
  · apply omegaGraph_of_term d.model
    exact ((Diagonal.term d.model mb ((first N 0).num d.model)).rightPart d.model).num d.model
  obtain ⟨z,mz,sol,ab,ba⟩ := (q i).2
  rw [← e] at sol
  rw [((matches_refl (f i).raw (k i)).agree ((f i).result d) sol (f i).founded).1]
  exact equivalent (sol.event (f i).inside mz (f i).founded _) (m i) ab ba

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Express
