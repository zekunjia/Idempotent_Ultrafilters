module

public import Idempotent_Ultrafilters.MassTableCode

/-! # Interleaving a mask and two profiles into a single binary stream -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law Law.Orbit Filter
open scoped Topology Classical symmDiff

variable {N W : Set V} {v : Mixed.Family} {R X A : Set ℕ}
  (d : System N W v R) (c : Word ≃ ℕ) (s : ℕ → Member d.B)

set_option synthInstance.maxSize 512


open Idempotent_Ultrafilters.Universe.Dyadic

def tripleDigits (z : Triple) (i : ℕ) : Bool :=
  Cube.pack (sampleDigits (weave c) (Law.Orbit.first z),z.2.2)
    (Equiv.natSumNatEquivNat.symm i)

theorem tripleDigits_continuous : Continuous (tripleDigits c) := by
  have f : Continuous Law.Orbit.first := continuous_fst.prodMk continuous_snd.fst
  exact continuous_pi fun i => (continuous_apply _).comp (Cube.pack_continuous.comp
    (((sampleDigits_continuous _).comp f).prodMk continuous_snd.snd))

theorem tripleDigits_even (z : Triple) (i : ℕ) :
    tripleDigits c z (i+i) = sampleDigits (weave c) (Law.Orbit.first z) i := by
  have e : i+i = Equiv.natSumNatEquivNat (Sum.inl i) := by
    rw [Equiv.natSumNatEquivNat_apply]; exact (two_mul i).symm
  rw [e,tripleDigits,Equiv.symm_apply_apply]
  rfl

theorem tripleDigits_odd (z : Triple) (i : ℕ) :
    tripleDigits c z (i+i+1) = z.2.2 i := by
  have e : i+i+1 = Equiv.natSumNatEquivNat (Sum.inr i) := by
    rw [Equiv.natSumNatEquivNat_apply]; exact congrArg (· + 1) (two_mul i).symm
  rw [e,tripleDigits,Equiv.symm_apply_apply]
  rfl

theorem tripleDigits_injective : Function.Injective (tripleDigits c) := by
  intro z t e
  have a : Law.Orbit.first z = Law.Orbit.first t := by
    apply (sampleHomeo (weave c)).injective
    funext i
    exact (tripleDigits_even c z i).symm.trans ((congrFun e _).trans (tripleDigits_even c t i))
  exact Prod.ext (congrArg (fun z : Law.Sample => z.1) a) (Prod.ext (congrArg (fun z : Law.Sample => z.2) a) (funext fun i =>
    (tripleDigits_odd c z i).symm.trans ((congrFun e _).trans (tripleDigits_odd c t i))))

namespace System

def tripleSegment (t : ℕ → V) (g x : V) :=
  SeedCode.zip (segment t x) {i | ZFSet.pair g (t i) ∈ x}

def slice (g : V) (k : ℕ) : V :=
  ZFSet.sep (fun x => ∀ i < Track.size k,
    i ∈ tripleSegment (fun j => (s j).val) g x ↔ Track.entry k i = 1) (world N d.H)

theorem slice_term (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) {n} {k : Env n → ℕ} {g : Env n → V}
    (hk : Number W k) (mg : Term W g) : Term W (fun u => d.slice s (g u) (k u)) := by
  apply (Term.param (inc (world_mem d.model d.universe_mem))).comprehend h
  apply allNat h
  have i := (Universe.first W (n+1)).num h
  have x := (Universe.first W n).weaken
  have j := (Universe.first W (n+2)).num h
  have a := SeedCode.zip_term h (segment_term h ms x)
    (realAbstraction h (fun v j => ZFSet.pair (g (drop (drop v))) (s j).val ∈ v 1)
      ((mg.weaken.weaken.weaken.pair (Diagonal.term h ms j) h).mem x.weaken))
  exact ((i.mem (Track.size_def h hk.lift.lift)).congr fun _ _ => nat_mem).imp
    ((FilterTest.digit i a).iff
      (((Track.entry_def h hk.lift.lift i).eq (Term.param (nat_mem_model h 1))).congr
        fun _ _ => nat_inj.eq_iff))

theorem tripleSegment_eq (a : Mask) (g : Member (masks N)) (n : ℕ) (x : V) :
    let b := board N d.H d.B n x
    let z := tripleRead a (pairScan c.toEmbedding s (origin d.model) g b)
    Dyadic.bits (tripleDigits c z) =
      tripleSegment (fun i => (s i).val) (if a = ∅ then ∅ else g.val) x := by
  intro b z
  ext j
  have cases : (∃ i, j = i+i) ∨ ∃ i, j = i+i+1 := by
    by_cases e : j % 2 = 0
    · exact Or.inl ⟨j/2, by omega⟩
    · exact Or.inr ⟨j/2, by omega⟩
  change tripleDigits c z j = true ↔ _
  unfold tripleSegment
  rcases cases with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [tripleDigits_even,SeedCode.zip_even]
    change i ∈ sampleCode (weave c)
      (sample c.toEmbedding s (read N d.H d.B n (turn N d.H ∅ x))) ↔ _
    rw [d.segment_eq]
    simp only [segment,nat_turn,symm_empty,pair_turn (empty_mask d.model) (d.sub (s _).property)]
  · rw [tripleDigits_odd,SeedCode.zip_odd]
    by_cases e : a = ∅ <;>
      simp only [z,b,tripleRead,Law.Orbit.assemble,forget,pairScan,scan,sample,side,board,read,
        Function.comp_apply,origin,e,ite_true,ite_false,decide_eq_true_eq,mem_ofPred_eq,
        pair_turn (empty_mask d.model) (d.sub (s _).property),symm_empty]

end System

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
