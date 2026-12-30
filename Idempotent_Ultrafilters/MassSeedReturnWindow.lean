module

public import Idempotent_Ultrafilters.MassBoardRecurrence
public import Idempotent_Ultrafilters.MassTrialWindow

/-! # Ordinary convergence for the charges of finite return windows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter
open scoped Classical Topology

variable {N : Set V} {H B F : V} {w : V → ℝ}

/-- Every test uses only active answer bits and finitely many translated
streams. Thus its approximating charges converge along the full sequence. -/
theorem trial_converges (h : TransitiveZF N) (mh : H ∈ N) (mb : B ∈ N) (sub : B ⊆ H)
    (hw : Charge N (world N H) w) (iv : Invariant N H B w)
    (ready : ∀ t ∈ B, Ready N H B w t) (fin : FiniteV F) (inc : F ⊆ ZFSet.prod (masks N) B)
    (U : V) (k n : ℕ) :
    ∃ c : ℝ, Tendsto (fun i => w (trial N H F U k n i)) atTop (𝓝 c) := by
  let d := TrialPattern.space h mh mb hw
  let _ : Finite (Member F) := (show {a | a ∈ F}.Finite from fin).to_subtype
  have single (m : ℕ) (a : Member F) :
      d.Readable (fun i x => Equation N H a.val m i x) := by
    obtain ⟨g,hg,t,ht,eq⟩ := ZFSet.mem_prod.mp (inc a.property)
    have bitAct : bit N (coords N H) (ZFSet.pair g t) ∈ d.C :=
      bit_supported h (coords_mem h mh) (pair_coords hg (sub ht)) (pair_coords hg ht)
    simp only [Equation,eq,leftPart_pair,rightPart_pair]
    apply Space.Readable.iff
    · apply (Space.Readable.atom bitAct).congr
      intro i x hx
      exact mem_bit.trans (and_iff_right hx)
    · exact TrialPattern.translated h mh mb sub hw iv hg (h.transitive mb ht) (ready t ht) m
  have tests (m : ℕ) : d.Readable (Test N H F m) := by
    apply (Space.Readable.all (R := fun a : Member F => fun i x =>
      Equation N H a.val m i x) (single m)).congr
    exact fun _ _ _ => ⟨fun e a ha => e ⟨a,ha⟩,fun e a => e _ a.property⟩
  let I := {m : Fin (n+1) // k ≤ m.val ∧ nat m.val ∈ U}
  obtain ⟨_,s,hs,es,_⟩ := Space.Readable.some (R := fun j : I => Test N H F j.val.val)
    (fun j => tests j.val.val)
  refine ⟨volume w s,(hs.2.tendsto h d.alg hw).congr' (Eventually.of_forall fun i => ?_)⟩
  apply congrArg w
  ext x
  rw [es,mem_trial]
  apply and_congr_right
  intro _
  exact ⟨fun ⟨m,t⟩ => ⟨_,Nat.le_of_lt_succ m.val.isLt,m.property.1,m.property.2,t⟩,
    fun ⟨m,mn,km,mu,t⟩ => ⟨⟨⟨m,Nat.lt_succ_of_le mn⟩,km,mu⟩,t⟩⟩

/-- Decode a finite set of internal pairs. The same list of requests works at
all cutoffs and approximation indices, even for an externally chosen set U. -/
theorem trial_board_windows (h : TransitiveZF N) (sub : B ⊆ H)
    (fin : FiniteV F) (inc : F ⊆ ZFSet.prod (masks N) B) :
    ∃ E : Finset (Member (masks N) × Member B), ∀ (U : Set ℕ) (k n i : ℕ),
      ZFSet.sep (fun x => board N H B i x ∈ boardWindow E U k n) (world N H) =
        trial N H F (real U) k n i := by
  let _ : Finite (Member F) := (show {a | a ∈ F}.Finite from fin).to_subtype
  let _ := Fintype.ofFinite (Member F)
  have decode (a : Member F) :
      ∃ p : Member (masks N) × Member B, a.val = ZFSet.pair p.1.val p.2.val := by
    obtain ⟨g,hg,t,ht,e⟩ := ZFSet.mem_prod.mp (inc a.property)
    exact ⟨(⟨g,hg⟩,⟨t,ht⟩),e⟩
  choose p ep using decode
  refine ⟨Finset.univ.image p,fun U k n i => ?_⟩
  ext x
  rw [ZFSet.mem_sep,mem_trial]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,mn,km,mu,agree⟩
    refine ⟨m,mn,km,mem_real.mpr mu,fun a ha => ?_⟩
    let b : Member F := ⟨a,ha⟩
    have e := agree (p b) (Finset.mem_image_of_mem p (Finset.mem_univ b))
    rw [agrees,Bool.eq_iff_iff] at e
    change Equation N H b.val m i x
    rw [ep b]
    simpa only [Equation,leftPart_pair,rightPart_pair,side,board,read,decide_eq_true_eq,
      pair_turn (empty_mask h) (sub (p b).2.property),symm_empty] using e.symm
  · rintro ⟨m,mn,km,mu,test⟩
    refine ⟨m,mn,km,mem_real.mp mu,fun q hq => ?_⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
    apply agrees_of_equation h sub
    rw [← ep a]
    exact test _ a.property

/-- Stability promotes the common ultrafilter reading to an ordinary limit. -/
theorem Reads.trial_limit {μ : ProbabilityMeasure (Board N B)} (r : Reads N H B w μ)
    (h : TransitiveZF N) (mh : H ∈ N) (mb : B ∈ N) (sub : B ⊆ H)
    (hw : Charge N (world N H) w) (iv : Invariant N H B w)
    (ready : ∀ t ∈ B, Ready N H B w t) (fin : FiniteV F) (inc : F ⊆ ZFSet.prod (masks N) B) :
    ∃ E : Finset (Member (masks N) × Member B), ∀ (U : Set ℕ) (k n : ℕ),
      Tendsto (fun i => w (trial N H F (real U) k n i)) atTop
        (𝓝 (μ.toMeasure.real (boardWindow E U k n))) := by
  obtain ⟨E,e⟩ := trial_board_windows h sub fin inc
  refine ⟨E,fun U k n => ?_⟩
  obtain ⟨c,lim⟩ := trial_converges h mh mb sub hw iv ready fin inc (real U) k n
  have u := (r _ (boardWindow_clopen E U k n)).congr'
    (Eventually.of_forall fun i => congrArg w (e U k n i))
  rw [tendsto_nhds_unique (lim.mono_left (Ultrafilter.of_le _)) u] at lim
  exact lim

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
