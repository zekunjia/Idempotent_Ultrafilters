module

public import Idempotent_Ultrafilters.TransferExtraWeave
public import Idempotent_Ultrafilters.MassRowAtoms

/-! # Internal codes of the marginal laws for outer enumerations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set MeasureTheory Words

variable {N W : Set V}

namespace Dyadic

theorem word_clopen (k : ℕ) : IsClopen {x | word k x} := by
  let R : Set (Fin (Track.size k) → Bool) :=
    {b | ∀ i, b i = true ↔ Track.entry k i.val = 1}
  have eq : {x | word k x} = front (Track.size k) ⁻¹' R := by
    ext x
    exact ⟨fun a i => a i.val i.isLt,fun a i hi => a ⟨i,hi⟩⟩
  rw [eq]
  exact (isClopen_discrete R).preimage (continuous_pi fun i => continuous_apply i.val)

/-- To code a probability one needs only the rational lower cuts of
the probabilities of the basic cylinders. -/
theorem code_of_comparisons (h : TransitiveZF W) (ν : CantorLaw)
    (lower : ∀ {n : ℕ} {k i j : Env n → ℕ}, Number W k → Number W i → Number W j →
      Definable W (fun u => Mass.frac (i u) (j u) < weight ν (k u))) :
    code ν ∈ reals W := by
  have t : RealTerm W (fun _ : Env 0 => code ν) := by
    apply realAbstraction h
    apply exNat h
    apply exNat h
    apply exNat h
    have x := ((first W 0).num h).lift.lift.lift
    have k := ((first W 1).num h).lift.lift
    have i := ((first W 2).num h).lift
    have j := (first W 3).num h
    exact (((numbered h k (numbered h i j)).eq x).congr fun _ _ =>
      nat_inj.eq_iff).and (lower k i j)
  exact t.closed Fin.elim0 (fun i => Fin.elim0 i)

end Dyadic

namespace Mass.FiniteSearch.System

open Idempotent_Ultrafilters.Universe.Dyadic

variable {v : Mixed.Family} {R : Set ℕ} (d : System N W v R) (c : Word ≃ ℕ)
  (s : ℕ → Member d.B)

set_option synthInstance.maxSize 512

/-- These conditions mention only fixed seed and answer coordinates,
never a row approximation or a limit chosen in the outer model. -/
def segment (s : ℕ → V) (x : V) : Set ℕ :=
  SeedCode.zip {i | nat i ∈ x} {i | ZFSet.pair ∅ (s i) ∈ x}

theorem segment_term (h : TransitiveZF W) {f : ℕ → V} (mf : omegaGraph f ∈ W)
    {n : ℕ} {x : Env n → V} (hx : Term W x) :
    RealTerm W (fun u => segment f (x u)) := by
  have i := (first W n).num h
  exact SeedCode.zip_term h
    (realAbstraction h (fun u j => nat j ∈ x u) (i.mem hx.weaken))
    (realAbstraction h (fun u j => ZFSet.pair ∅ (f j) ∈ x u)
      (((Term.param h.empty).pair (Diagonal.term h mf i) h).mem hx.weaken))

def prefixSlice (k : ℕ) : V :=
  ZFSet.sep (fun x => ∀ i < Track.size k,
    i ∈ segment (fun j => (s j).val) x ↔ Track.entry k i = 1) (world N d.H)

theorem section_term (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) {n : ℕ} {k : Env n → ℕ} (hk : Number W k) :
    Term W (fun u => d.prefixSlice s (k u)) := by
  have mx := inc (world_mem d.model d.universe_mem)
  apply (Term.param mx).comprehend h
  apply allNat h
  have i := (first W (n+1)).num h
  have a := segment_term h ms (first W n).weaken
  exact ((i.mem (Track.size_def h hk.lift.lift)).congr fun _ _ => nat_mem).imp
    ((FilterTest.digit i a).iff
      (((Track.entry_def h hk.lift.lift i).eq (Term.param (nat_mem_model h 1))).congr
        fun _ _ => nat_inj.eq_iff))

theorem segment_eq (n : ℕ) (x : V) :
    sampleCode (weave c) (sample c.toEmbedding s (read N d.H d.B n x)) =
      segment (fun j => (s j).val) x := by
  rw [sampleCode_weave]
  simp only [segment,sample,read,Equiv.toEmbedding_apply,Equiv.apply_symm_apply,decide_eq_true_eq]

/-- Every finite window is already a ground event even if the sequence
of labels is available only in the larger universe. -/
theorem section_mass (k : ℕ) :
    d.prefixSlice s k ∈ d.stage.C ∧
      weight ((d.law.map (sample c.toEmbedding s)).map (sampleDigits (weave c))) k =
        d.w (d.prefixSlice s k) := by
  let f := sampleDigits (weave c) ∘ sample c.toEmbedding s
  let A := f ⁻¹' {x | word k x}
  have cf : Continuous f := (sampleDigits_continuous _).comp
    ((continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _))
  have ca : IsClopen A := (word_clopen k).preimage cf
  have eq (n : ℕ) (x : V) :
      read N d.H d.B n x ∈ A ↔
        ∀ i < Track.size k, i ∈ segment (fun j => (s j).val) x ↔ Track.entry k i = 1 := by
    rw [← d.segment_eq c s n x]
    rfl
  have mem : d.prefixSlice s k ∈ d.stage.C := by
    have e : d.prefixSlice s k =
        ZFSet.sep (fun x => read N d.H d.B 0 x ∈ A) (world N d.H) := by
      ext x
      rw [prefixSlice,ZFSet.mem_sep,ZFSet.mem_sep]
      exact and_congr_right fun _ => (eq 0 x).symm
    rw [e]
    exact (active_alg d.model d.universe_mem d.labels_mem).clopen _
      (read_active d.model d.universe_mem d.labels_mem d.sub d.valid 0) A ca
  have seen : d.Visible (constant (d.prefixSlice s k)) A := by
    refine ⟨d.stage.constant_event mem,ca,?_⟩
    intro n x hx
    rw [readAt_constant, prefixSlice,ZFSet.mem_sep,and_iff_right hx]
    exact eq n x
  refine ⟨mem,?_⟩
  rw [Law.Cube.map_map _ (sampleDigits_measurable _) (sample_measurable _ _),weight,
    measureReal_def,ProbabilityMeasure.map_apply' _
      ((sampleDigits_measurable _).comp (sample_measurable _ _)).aemeasurable
      (Law.Cube.measurable (word_clopen k))]
  exact seen.volume_eq.trans (volume_constant _ _)

theorem marginal_code (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) :
    code ((d.law.map (sample c.toEmbedding s)).map (sampleDigits (weave c))) ∈ reals W := by
  obtain ⟨L,mL,e⟩ := Internal.code d.charge.coded d.model d.stage.alg.family
  apply code_of_comparisons h
  intro n k i j hk hi hj
  have t := d.section_term s h inc ms hk
  apply ((t.pair (hi.pair hj h) h).mem (Term.param (inc mL))).congr
  intro u _
  obtain ⟨a,b⟩ := d.section_mass c s (k u)
  rw [b]
  exact e _ a _ _

end Mass.FiniteSearch.System

end Idempotent_Ultrafilters.Universe
