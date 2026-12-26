module

public import Idempotent_Ultrafilters.RelComputed
public import Idempotent_Ultrafilters.RelProductSeq

/-! # Abstraction over a real variable with varying parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

variable {k : ℕ}

theorem familyAbstraction (h : TransitiveZF M) (P : Env k → Set ℕ → Prop)
    (hp : Definable M fun v : Env (k+1) => P (drop v) (asReal (v 0))) :
    Term M (fun v => family {A ∈ reals M | P v A}) := by
  have e (v : Env k) (z : V) : z ∈ family (reals M) ∧ P v (asReal z) ↔
      z ∈ family {A ∈ reals M | P v A} := by
    rw [mem_family_iff,mem_family_iff]
    constructor
    · rintro ⟨⟨A,ha,rfl⟩,hz⟩
      exact ⟨A,⟨ha,by rwa [asReal_real] at hz⟩,rfl⟩
    · rintro ⟨A,⟨ha,hp'⟩,rfl⟩
      exact ⟨⟨A,ha,rfl⟩,by rwa [asReal_real]⟩
  have hm (v : Env k) (hv : ∀ i, v i ∈ M) : family {A ∈ reals M | P v A} ∈ M := by
    obtain ⟨y,hy,he⟩ := hp.slice h (reals_mem h) hv
    suffices y = family {A ∈ reals M | P v A} by rwa [← this]
    ext z
    rw [he,drop_cons,Fin.cons_zero,e]
  apply Term.of_graph hm
  have g := ((first M (k+1)).mem (first M k).weaken).iff
    (((first M (k+1)).mem (Term.param (reals_mem h))).and
      (hp.reindex (liftIndex (Fin.succ : Fin k → Fin (k+1)))))
  apply g.all.congr
  intro v hv
  simp only [cons_comp,drop_cons,Fin.cons_zero]
  exact ⟨fun hg => h.extensionality (hv 0) (hm _ (fun i => hv i.succ))
    (fun z hz => (hg z hz).trans (e _ z)),fun he z _ => by rw [he]; exact (e _ z).symm⟩

end Idempotent_Ultrafilters.Universe.Rel
