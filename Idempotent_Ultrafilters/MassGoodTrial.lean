module

public import Idempotent_Ultrafilters.MassTrial
public import Idempotent_Ultrafilters.MassActiveTurn
public import Idempotent_Ultrafilters.MassStreamOps

/-! # Finite trials are events in the active algebra -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set
open scoped symmDiff

variable {M : Set V} {H B F X C : V} {w : V → ℝ}

namespace Algebra

theorem symm (alg : Algebra M X C) {A B : V} (ha : A ∈ C) (hb : B ∈ C) : A ∆ B ∈ C :=
  alg.join _ (alg.diff _ ha _ hb) _ (alg.diff _ hb _ ha)

theorem iff_sep (alg : Algebra M X C) {A B : V} (ha : A ∈ C) (hb : B ∈ C) :
    ZFSet.sep (fun x => x ∈ A ↔ x ∈ B) X ∈ C := by
  have e : ZFSet.sep (fun x => x ∈ A ↔ x ∈ B) X = X \ (A ∆ B) := by
    ext z
    simp only [ZFSet.mem_sep,ZFSet.mem_sdiff,mem_symm]
    tauto
  rw [e]
  exact alg.diff _ alg.univ _ (alg.symm ha hb)

variable {ι : Type*} {S : Set ι}

theorem all_sep (alg : Algebra M X C) (fin : S.Finite) (P : ι → V → Prop)
    (ev : ∀ i ∈ S, ZFSet.sep (P i) X ∈ C) :
    ZFSet.sep (fun x => ∀ i ∈ S, P i x) X ∈ C := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    have e : ZFSet.sep (fun x => ∀ i ∈ (∅ : Set ι), P i x) X = X := by ext; simp
    rw [e]
    exact alg.univ
  | @insert i S _ _ ih =>
    have e : ZFSet.sep (fun x => ∀ j ∈ insert i S, P j x) X =
        ZFSet.sep (P i) X ∩ ZFSet.sep (fun x => ∀ j ∈ S, P j x) X := by
      ext z
      simp only [ZFSet.mem_sep,ZFSet.mem_inter,Set.forall_mem_insert]
      tauto
    rw [e]
    exact alg.inter _ (ev _ (mem_insert i S)) _ (ih fun j hj => ev _ (mem_insert_of_mem i hj))

theorem exists_sep (alg : Algebra M X C) (fin : S.Finite) (P : ι → V → Prop)
    (ev : ∀ i ∈ S, ZFSet.sep (P i) X ∈ C) :
    ZFSet.sep (fun x => ∃ i ∈ S, P i x) X ∈ C := by
  have e : ZFSet.sep (fun x => ∃ i ∈ S, P i x) X =
      X \ ZFSet.sep (fun x => ∀ i ∈ S, ¬ P i x) X := by
    ext z
    simp only [ZFSet.mem_sep,ZFSet.mem_sdiff,← not_exists,exists_prop]
    exact and_congr_right fun hz => by rw [and_iff_right hz,not_not]
  rw [e]
  apply alg.diff _ alg.univ _ (alg.all_sep fin (fun i x => ¬ P i x) ?_)
  intro i hi
  have t : ZFSet.sep (fun x => ¬ P i x) X = X \ ZFSet.sep (P i) X := by
    ext z
    simp only [ZFSet.mem_sep,ZFSet.mem_sdiff]
    tauto
  rw [t]
  exact alg.diff _ alg.univ _ (ev i hi)

end Algebra

theorem trial_active (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H)
    (ready : ∀ t ∈ B, Ready M H B w t) (fin : FiniteV F) (inc : F ⊆ ZFSet.prod (masks M) B)
    (U : V) (k n i : ℕ) : trial M H F U k n i ∈ active M H B := by
  have alg := active_alg h mh mb
  let S := {m : ℕ | m ≤ n ∧ k ≤ m ∧ nat m ∈ U}
  have fs : S.Finite := (finite_Iic n).subset (fun _ e => e.1)
  have eq : trial M H F U k n i =
      ZFSet.sep (fun x => ∃ m ∈ S, Test M H F m i x) (world M H) := by
    ext x
    simp only [mem_trial,ZFSet.mem_sep,S,mem_ofPred_eq,and_assoc]
  rw [eq]
  apply alg.exists_sep fs (fun m => Test M H F m i)
  intro m _
  apply alg.all_sep (S := {a | a ∈ F}) fin (fun a => Equation M H a m i)
  intro a ha
  obtain ⟨g,hg,t,ht,rfl⟩ := ZFSet.mem_prod.mp (inc ha)
  have e := bit_supported h (coords_mem h mh) (pair_coords hg (sub ht)) (pair_coords hg ht)
  have b := turn_active h mh sub hg ((ready t ht m).2.1 i)
  have r := alg.iff_sep e b
  apply Eq.mp _ r
  apply congrArg (fun E => E ∈ active M H B)
  ext x
  simp only [ZFSet.mem_sep,mem_bit,mem_inverse,Equation,leftPart_pair,rightPart_pair]
  tauto

end Idempotent_Ultrafilters.Universe.Mass
