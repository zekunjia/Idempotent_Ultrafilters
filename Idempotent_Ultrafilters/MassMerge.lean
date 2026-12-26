module

public import Idempotent_Ultrafilters.MassDemand
public import Idempotent_Ultrafilters.UniverseBase

/-! # Merging a finite list of translated demands -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Demand

open ForcingName Set
open scoped symmDiff

variable {M : Set V} {B L t : V} {w : Mixed.Family}

private theorem common_base (free : FreeBase (reals M) w)
    {S : Set V} (fin : S.Finite) (ok : ∀ a ∈ S, base (leftPart a) ∈ family w) :
    ∃ U ∈ family w, ∀ a ∈ S, U ⊆ base (leftPart a) := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨_,mem_family.mpr free.univ,fun _ e => e.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨U,hu,inc⟩ := ih (fun b hb => ok b (mem_insert_of_mem _ hb))
    obtain ⟨X,hx,rfl⟩ := mem_family_iff.mp hu
    obtain ⟨Y,hy,ey⟩ := mem_family_iff.mp (ok a (mem_insert _ _))
    refine ⟨_,mem_family.mpr (free.inter hx hy),?_⟩
    intro b hb z hz
    obtain ⟨n,⟨nx,ny⟩,rfl⟩ := mem_real_iff.mp hz
    rcases mem_insert_iff.mp hb with rfl|hb
    · rwa [← ey,mem_real]
    · exact inc b hb (mem_real.mpr nx)

/-- All old coordinates demanded by any of the finite list of requests
are tested simultaneously, under every translate by the finite group.
The fresh label itself need not be an old coordinate. -/
theorem merge (h : TransitiveZF M) (mb : B ∈ M) (free : FreeBase (reals M) w)
    (fin : FiniteV L)
    (ok : ∀ a ∈ L, Valid M (family w) (insert t B) (leftPart a)) :
    ∃ Γ, Γ ⊆ masks M ∧ FiniteV Γ ∧ ∅ ∈ Γ ∧ (∀ g ∈ Γ, ∀ j ∈ Γ, g ∆ j ∈ Γ) ∧
      (∀ a ∈ L, mask (leftPart a) ∈ Γ) ∧
      ∃ E, FiniteV E ∧ E ⊆ ZFSet.prod (masks M) B ∧
      ∃ U ∈ family w, ∃ k : ℕ,
      (∀ a ∈ L, U ⊆ base (leftPart a) ∧ start (leftPart a) ≤ k ∧ num (rightPart a) ≤ k) ∧
      ∀ a ∈ L, ∀ g ∈ Γ, ∀ j ∈ masks M, ∀ b ∈ B, ZFSet.pair j b ∈ tests (leftPart a) →
        ZFSet.pair (g ∆ j) b ∈ E := by
  let S := {a | a ∈ L}
  have fs : S.Finite := fin
  have fm := fs.image (fun a => mask (leftPart a))
  obtain ⟨F,_,eF⟩ := finite_collection h fm (by
    rintro _ ⟨a,ha,rfl⟩
    exact (mem_masks.mp (ok a ha).1).1)
  have ff : FiniteV F := fm.subset fun _ hz => (eF _).mp hz
  have sf : F ⊆ masks M := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := (eF z).mp hz
    exact (ok a ha).1
  obtain ⟨Γ,sg,fg,eg,inc,cl⟩ := mask_group h ff sf
  refine ⟨Γ,sg,fg,eg,cl,fun a ha => inc ((eF _).mpr ⟨a,ha,rfl⟩),?_⟩
  let T := ⋃ a ∈ S, {z | z ∈ tests (leftPart a)}
  have ft : T.Finite := fs.biUnion fun a ha => (ok a ha).2.1
  let shift (g z : V) := ZFSet.pair (g ∆ leftPart z) (rightPart z)
  let D := ⋃ g ∈ {g | g ∈ Γ}, shift g '' T
  have fd : D.Finite := (show {g | g ∈ Γ}.Finite from fg).biUnion fun g _ => ft.image (shift g)
  have fe := fd.inter_of_left {z | z ∈ ZFSet.prod (masks M) B}
  obtain ⟨E,_,eE⟩ := finite_collection h fe (by
    intro z hz
    obtain ⟨g,hg,b,hb,rfl⟩ := ZFSet.mem_prod.mp hz.2
    exact ordered_mem h (mem_masks.mp hg).1 (h.transitive mb hb))
  obtain ⟨U,hu,su⟩ := common_base free fs (fun a ha => (ok a ha).2.2.2)
  obtain ⟨k,hk⟩ := (fs.image fun a => max (start (leftPart a)) (num (rightPart a))).bddAbove
  refine ⟨E,fe.subset (fun _ hz => (eE _).mp hz),fun _ hz => ((eE _).mp hz).2,
    U,hu,k,fun a ha => ⟨su a ha,max_le_iff.mp (hk ⟨a,ha,rfl⟩)⟩,?_⟩
  intro a ha g hg j hj b hb e
  refine (eE _).mpr ⟨?_,ZFSet.pair_mem_prod.mpr ⟨mask_xor h (sg hg) hj,hb⟩⟩
  exact mem_biUnion hg ⟨ZFSet.pair j b,mem_biUnion ha e,by simp [shift]⟩

end Idempotent_Ultrafilters.Universe.Mass.Demand
