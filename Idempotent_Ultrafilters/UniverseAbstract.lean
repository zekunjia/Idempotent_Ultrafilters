module

public import Idempotent_Ultrafilters.UniverseMixed

/-! # Set abstraction with a varying finite list of parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {k : ℕ} {M : Set V}

theorem Definable.slice {P : Env (k+1) → Prop}
    (hp : Definable M P) (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    {v : Env k} (hv : ∀ i, v i ∈ M) :
    ∃ y ∈ M, ∀ z, z ∈ y ↔ z ∈ x ∧ P (Fin.cons z v) := by
  obtain ⟨l,a,ha,φ,hφ⟩ := hp
  let idx : Fin (k+1+l) → Fin (k+l+1) :=
    Fin.append (Fin.cons 0 (fun i : Fin k => (Fin.castAdd l i).succ))
      (fun i : Fin l => (Fin.natAdd k i).succ)
  have hm : ∀ i, Fin.append v a i ∈ M := by
    intro i
    cases i using Fin.addCases <;> simp [hv,ha]
  obtain ⟨y,hy,hz⟩ := h.separates (k+l) (subst φ idx) (Fin.append v a) hm x hx
  refine ⟨y,hy,fun z => (hz z).trans (and_congr_right fun hzx => ?_)⟩
  have e : Fin.cons z (Fin.append v a) ∘ idx = Fin.append (Fin.cons z v) a := by
    funext i
    cases i using Fin.addCases with
    | left j => cases j using Fin.cases <;> simp [idx]
    | right j => simp [idx]
  rw [sat_subst,e]
  exact (hφ _ (cons_mem (h.transitive hx hzx) hv)).symm

theorem realAbstraction (h : TransitiveZF M) (P : Env k → ℕ → Prop)
    (hp : Definable M fun v : Env (k+1) => P (drop v) (num (v 0))) :
    RealTerm M (fun v => {m | P v m}) := by
  have hm (v : Env k) (hv : ∀ i, v i ∈ M) : real {m | P v m} ∈ M := by
    obtain ⟨y,hy,he⟩ := hp.slice h h.infinity hv
    suffices real {m | P v m} = y by rwa [this]
    ext z
    rw [he,mem_real_iff,drop_cons,Fin.cons_zero,mem_omega]
    constructor
    · rintro ⟨m,hp',rfl⟩
      exact ⟨⟨m,rfl⟩,by rwa [num_nat]⟩
    · rintro ⟨⟨m,rfl⟩,hp'⟩
      exact ⟨m,by rwa [num_nat] at hp',rfl⟩
  apply Term.of_graph hm
  have g := ((first M (k+1)).mem (first M k).weaken).iff
    (((first M (k+1)).mem (Term.param h.infinity)).and
      (hp.reindex (liftIndex (Fin.succ : Fin k → Fin (k+1)))))
  apply g.all.congr
  intro v hv
  change (∀ z ∈ M, z ∈ v 0 ↔ z ∈ ZFSet.omega ∧
    P (drop (Fin.cons z v ∘ liftIndex Fin.succ))
      (num ((Fin.cons z v ∘ liftIndex Fin.succ) 0))) ↔
      v 0 = real {m | P (drop v) m}
  simp only [cons_comp,drop_cons,Fin.cons_zero]
  have e (z : V) : z ∈ ZFSet.omega ∧ P (drop v) (num z) ↔ z ∈ real {m | P (drop v) m} := by
    rw [mem_omega,mem_real_iff]
    constructor
    · rintro ⟨⟨m,rfl⟩,hx⟩
      exact ⟨m,by rwa [num_nat] at hx,rfl⟩
    · rintro ⟨m,hx,rfl⟩
      exact ⟨⟨m,rfl⟩,by rwa [num_nat]⟩
  exact ⟨fun hg => h.extensionality (hv 0) (hm _ (fun i => hv i.succ))
    (fun z hz => (hg z hz).trans (e z)),fun he z _ => by rw [he]; exact (e z).symm⟩

end Idempotent_Ultrafilters.Universe
