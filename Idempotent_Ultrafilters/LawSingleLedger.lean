module

public import Idempotent_Ultrafilters.MassCircuitCoupling

/-! # Ground lookup for oracle gates at arbitrary positions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Set Words Law.Orbit

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}
  {c : Word ↪ ℕ} {C : Listing}

set_option synthInstance.maxSize 512

/-- Lookup by program and instruction number. This is a ground object;
it does not require a listing of all the programs in the ground. -/
theorem instructions (d : System N W v R) :
    ∃ D ∈ N, ∀ (P : Program N) (i : ℕ), 2 ≤ opcode P.raw i → ∀ a ∈ d.B,
      ZFSet.pair (ZFSet.pair P.raw (nat i)) a ∈ D ↔
        d.name (inputs P.raw i (P.values d)) = a := by
  let Q (b a : V) := ∃ x ∈ N, Solves d (leftPart b) x ∧
    d.name (inputs (leftPart b) (num (rightPart b)) x) = a
  have defn : Definable N fun z : Env 2 => Q (z 0) (z 1) := by
    apply Hierarchy.exValue
    have b := (first N 1).weaken
    have p := b.leftPart d.model
    have x := first N 2
    have i := (b.rightPart d.model).num d.model
    exact (solves_def d p x).and ((d.name_term
      (inputs_term d.model p i x)).eq (Term.var N (1 : Fin 2)).weaken)
  have mp := ((Term.param (pool_mem d.model)).product
    (Term.param d.model.infinity) d.model).closed Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨D,md,e⟩ := relation_set d.model mp d.labels_mem (R := Q) defn
  refine ⟨D,md,fun P i op a ma => ?_⟩
  rw [e]
  constructor
  · rintro ⟨_,_,_,_,u,r⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp r
    simp only [Q,leftPart_pair,rightPart_pair,num_nat] at u
    obtain ⟨x,_,hs,hx⟩ := u
    exact (congrArg d.name (((matches_refl _ _).agree (P.result d) hs P.founded).2 op)).trans hx
  intro eq
  refine ⟨_,ZFSet.pair_mem_prod.mpr ⟨code_mem d.model P.inside,nat_mem_omega i⟩,
    _,ma,?_,rfl⟩
  simp only [Q,leftPart_pair,rightPart_pair,num_nat]
  exact ⟨_,P.values_mem d,P.result d,eq⟩

namespace Presentation

variable (L : Presentation N W c C) (d : System N W v R)

def Respects (z : Law.Sample) :=
  ∀ i j, L.labels d i = L.labels d j → z.2 i = z.2 j

theorem oracle_table (h : TransitiveZF W) (inc : N ⊆ W) {z : Law.Sample}
    (mz : {i | z.2 i = true} ∈ reals W) (hz : L.Respects d z) :
    ∃ O ∈ W, ∀ i k, 3 ≤ opcode (L.program i).raw k →
      (ZFSet.pair (L.program i).raw (nat k) ∈ O ↔ L.truth i k z) := by
  obtain ⟨D,md,eq⟩ := instructions d
  have ms := L.labels_mem d h inc
  let s := omegaGraph (fun j => (L.labels d j).val)
  have defn : Definable W fun u : Env 1 => ∃ j ∈ real {i | z.2 i = true},
      ZFSet.pair (u 0) (readAt s (num j)) ∈ D := by
    apply Tower.bex h (Term.param (mem_reals.mp mz))
    exact (Term.param (inc md)).relation (first W 0).weaken
      ((Term.param ms).readAt ((first W 1).num h) h) h
  have dp := ((Term.param (inc (pool_mem d.model))).product
    (Term.param h.infinity) h).closed Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨O,mo,e⟩ := defn.separate h dp
  refine ⟨O,mo,fun i k op => ?_⟩
  obtain ⟨j,match',truth⟩ := L.oracle i k op
  have ask (u) : ZFSet.pair (ZFSet.pair (L.program i).raw (nat k))
      (readAt s (num (nat u))) ∈ D ↔ L.labels d j = L.labels d u := by
    rw [num_nat,show readAt s u = (L.labels d u).val from readAt_graph _ _,
      eq _ _ (by omega) _ (L.labels d u).property,(L.program i).tag_at d match']
    exact Subtype.val_injective.eq_iff
  rw [e,truth]
  constructor
  · rintro ⟨_,a,ma,b⟩
    obtain ⟨u,mu,rfl⟩ := mem_real_iff.mp ma
    exact (hz _ _ ((ask u).mp b)).trans mu
  intro t
  exact ⟨ZFSet.pair_mem_prod.mpr ⟨code_mem d.model (L.program i).inside,nat_mem_omega k⟩,
    _,mem_real.mpr t,(ask j).mpr rfl⟩

end Presentation

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
