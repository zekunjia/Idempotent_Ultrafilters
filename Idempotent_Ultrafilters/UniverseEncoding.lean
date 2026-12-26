module

public import Idempotent_Ultrafilters.UniverseSelective
public import Idempotent_Ultrafilters.BasisCode

/-! # Coding functions on numbers by reals, absolutely between transitive models -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M N : Set V} {k : ℕ} {a b : Env k → ℕ} {f : ℕ → ℕ}

theorem numbered (h : TransitiveZF M) (ha : Number M a) (hb : Number M b) :
    Number M fun v => Bases.cell (a v) (b v) :=
  plus h (times h (plus h ha hb) (plus h ha hb)) ha

def codeGraph (f : ℕ → ℕ) : Set ℕ := range fun i => Bases.cell i (f i)

theorem cell_mem {i j : ℕ} : Bases.cell i j ∈ codeGraph f ↔ f i = j := by
  constructor
  · rintro ⟨a,he⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective he
    rfl
  · rintro rfl
    exact ⟨i,rfl⟩

theorem numeric_real (h : TransitiveZF M) (hf : omegaGraph (fun i => nat (f i)) ∈ M) :
    codeGraph f ∈ reals M := by
  have hp : Definable M fun v : Env 1 => ∃ i, Bases.cell i (f i) = num (v 0) := by
    apply exNat h
    have hi := (first M 1).num h
    exact ((numbered h hi (apply_number h hf hi)).eq
      ((first M 0).num h).lift).congr fun _ _ => nat_inj.eq_iff
  exact (realAbstraction h (fun _ : Env 0 => fun n => ∃ i, Bases.cell i (f i) = n)
    hp).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem code_numeric (h : TransitiveZF M) (hf : codeGraph f ∈ reals M) (ha : Number M a) :
    Number M fun v => f (a v) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have hr : RealTerm M (fun _ : Env (k+1) => codeGraph f) := Term.param hf
  apply (((first M k).mem (Term.param h.infinity)).and
    (FilterTest.digit (numbered h ha.lift ((first M k).num h)) hr)).congr
  intro v _
  change v 0 ∈ ZFSet.omega ∧ Bases.cell (a (drop v)) (num (v 0)) ∈ codeGraph f ↔
    v 0 = nat (f (a (drop v)))
  rw [cell_mem]
  exact ⟨fun e => (nat_num e.1).symm.trans (congrArg nat e.2.symm),
    fun e => ⟨e.symm ▸ nat_mem_omega _,by rw [e,num_nat]⟩⟩

theorem graph_iff (h : TransitiveZF M) :
    omegaGraph (fun i => nat (f i)) ∈ M ↔ codeGraph f ∈ reals M := by
  refine ⟨numeric_real h,fun hf => ?_⟩
  have hg := code_numeric h hf ((first M 0).num h)
  obtain ⟨g,hm,he⟩ := hg.graph_mem h h.infinity
  convert hm using 1
  ext z
  rw [mem_omegaGraph,he]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨nat i,nat_mem_omega _,by simp⟩
  · rintro ⟨x,hx,heq⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hx
    exact ⟨i,by simpa only [num_nat] using heq⟩

theorem selective_iff (hM : TransitiveZF M) (hN : TransitiveZF N)
    (he : reals M = reals N) (U : Mixed.Family) : SelectiveOn M U ↔ SelectiveOn N U := by
  unfold SelectiveOn
  simp only [graph_iff hM,graph_iff hN,he]

end Idempotent_Ultrafilters.Universe
