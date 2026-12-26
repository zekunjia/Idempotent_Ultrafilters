module

public import Idempotent_Ultrafilters.PureDiagonal
public import Idempotent_Ultrafilters.UniverseChoicePicks

/-!
# A simultaneous diagonal for finite stems

Internal choice first selects one admissible member for each finite
stem. At stage i, the row is the intersection of all the selected members
whose stems lie below or at i. The previous diagonal lemma applies
because the relation defining those rows is internal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName Set

variable {M : Set V} {w : Mixed.Family}

theorem finite_intersection (hu : Mixed.FreeOn (reals M) w)
    {α : Type} {F : Set α} (hf : F.Finite) (Y : α → Set ℕ) (hy : ∀ s ∈ F, Y s ∈ w) :
    {j | ∀ s ∈ F, j ∈ Y s} ∈ w := by
  induction F, hf using Finite.induction_on with
  | empty => simpa using hu.univ
  | @insert s F _ _ ih =>
    have e : {j | ∀ t ∈ insert s F, j ∈ Y t} = Y s ∩ {j | ∀ t ∈ F, j ∈ Y t} := by
      ext j
      simp
    rw [e]
    exact hu.inter (hy s (mem_insert _ _)) (ih fun t ht => hy t (mem_insert_of_mem _ ht))

theorem stems (h : TransitiveZF M) (hc : InternalChoice M) (hw : family w ∈ M)
    (hs : SelectiveOn M w) {T : V} (ht : T ∈ M)
    (he : ∀ s : Set ℕ, s.Finite → ∃ B ∈ w, ZFSet.pair (real s) (real B) ∈ T) :
    ∃ A ∈ w, ∀ i ∈ A, ∀ s ⊆ Iic i, ∃ B ∈ w, ZFSet.pair (real s) (real B) ∈ T ∧
      ∀ j ∈ A, i < j → j ∈ B := by
  obtain ⟨f,hf,hu,hpick⟩ := hc.picks h _ hw
  let Y (s : Set ℕ) := asReal (applyGraph f (successors (family w) T (real s)))
  have hy (s : Set ℕ) (hfin : s.Finite) : Y s ∈ w ∧ ZFSet.pair (real s) (real (Y s)) ∈ T := by
    obtain ⟨B,hb,he'⟩ := he s hfin
    have hm := successors_mem h hw ht (Two.finite_real h hfin)
    have hx := hpick _ hm (fun _ hz => (mem_successors.mp hz).1)
      ⟨real B,mem_successors.mpr ⟨mem_family.mpr hb,he'⟩⟩
    obtain ⟨hx,he''⟩ := mem_successors.mp hx
    obtain ⟨C,hC,eq⟩ := mem_family_iff.mp hx
    have e : Y s = C := by unfold Y; rw [← eq,asReal_real]
    rw [e,eq]
    exact ⟨hC,he''⟩
  let R (i j : ℕ) := ∀ s ∈ 𝒫 (Iic i), j ∈ Y s
  have hr : Diagonal.BinaryTest M R := by
    intro k i j hi hj
    have d : Definable M (fun v => ∀ s ∈ reals M,
        (∀ n ∈ s, n ≤ i v) → j v ∈ Y s) := by
      apply FilterTest.forallReal h
      have u := (first M k).toReal h
      apply Definable.imp
      · apply allNat h
        have n := (first M (k+1)).num h
        exact (FilterTest.digit n u.weaken).imp (Diagonal.le n hi.lift.lift)
      · exact FilterTest.digit hj.lift
          (((Term.param hf).app (successors_definable h hw ht u) h (fun _ _ => hu)).toReal h)
    apply d.congr
    intro v _
    exact ⟨fun e s hsub => e s (Two.finite_real h ((finite_Iic _).subset hsub))
      (fun _ hn => hsub hn),fun e s _ hb => e s (fun _ hn => hb _ hn)⟩
  have hw' (i : ℕ) : {j | R i j} ∈ w := finite_intersection hs.1 (finite_Iic i).powerset Y
    fun s hsub => (hy s ((finite_Iic i).subset hsub)).1
  obtain ⟨A,ha,hd⟩ := diagonal_test h hs hr hw'
  refine ⟨A,ha,fun i hi s hsub => ?_⟩
  obtain ⟨hw'',he'⟩ := hy s ((finite_Iic i).subset hsub)
  exact ⟨_,hw'',he',fun j hj hij => hd i hi j hj hij s hsub⟩

end Idempotent_Ultrafilters.Universe.Pure
