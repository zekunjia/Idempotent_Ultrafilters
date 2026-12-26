module

public import Idempotent_Ultrafilters.MassChargeOps
public import Idempotent_Ultrafilters.UniverseSequence

/-! # Finite groups of masks under symmetric difference -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set
open scoped symmDiff

variable {M : Set V} {a b g F Γ : V}

def masks (M : Set V) : V := internalPower M ZFSet.omega

theorem masks_mem (h : TransitiveZF M) : masks M ∈ M :=
  internalPower_mem h h.infinity

theorem mem_masks : a ∈ masks M ↔ a ∈ M ∧ a ⊆ ZFSet.omega := mem_internalPower

theorem empty_mask (h : TransitiveZF M) : ∅ ∈ masks M :=
  mem_masks.mpr ⟨h.empty,fun _ e => (ZFSet.notMem_empty _ e).elim⟩

theorem mask_xor (h : TransitiveZF M) (ha : a ∈ masks M) (hb : b ∈ masks M) :
    a ∆ b ∈ masks M := by
  obtain ⟨ma,sa⟩ := mem_masks.mp ha
  obtain ⟨mb,sb⟩ := mem_masks.mp hb
  exact mem_masks.mpr ⟨internal_symm h ma mb,fun _ e =>
    (mem_symm.mp e).elim (fun p => sa p.1) (fun p => sb p.1)⟩

theorem translation_term (h : TransitiveZF M) (hg : g ∈ M) :
    Endomap M (fun a => g ∆ a) :=
  fun ha => (Term.param hg).symmetric ha h

theorem symm_comm (a b : V) : a ∆ b = b ∆ a := by
  ext z
  rw [mem_symm,mem_symm,or_comm]

theorem symm_assoc (a b c : V) : (a ∆ b) ∆ c = a ∆ (b ∆ c) := by
  ext z
  simp only [mem_symm]
  tauto

@[simp] theorem symm_empty (a : V) : a ∆ ∅ = a := by
  ext z
  simp [mem_symm]

@[simp] theorem symm_self (a : V) : a ∆ a = ∅ := by
  ext z
  simp [mem_symm]

@[simp] theorem symm_cancel (a b : V) : a ∆ (a ∆ b) = b := by
  rw [← symm_assoc,symm_self,symm_comm,symm_empty]

theorem translate_bijOn (closed : ∀ g ∈ Γ, ∀ a ∈ Γ, g ∆ a ∈ Γ) (hg : g ∈ Γ) :
    BijOn (fun a => g ∆ a) {a | a ∈ Γ} {a | a ∈ Γ} := by
  have inv : Function.Involutive (fun a : V => g ∆ a) := symm_cancel g
  exact ⟨fun _ ha => closed g hg _ ha,inv.injective.injOn,
    fun a ha => ⟨_,closed g hg a ha,inv a⟩⟩

/-- Adjoining a generator to a finite group takes the union of that group
and its translate; the translates may coincide. -/
private theorem close_masks (h : TransitiveZF M) {S : Set V} (fin : S.Finite)
    (sub : ∀ a ∈ S, a ∈ masks M) :
    ∃ T : Set V, (∀ a ∈ T, a ∈ masks M) ∧ T.Finite ∧ (∅ : V) ∈ T ∧ S ⊆ T ∧
      ∀ g ∈ T, ∀ a ∈ T, g ∆ a ∈ T := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨{∅},by simpa using empty_mask h,finite_singleton _,rfl,
      empty_subset _,by simp⟩
  | @insert a S _ _ ih =>
    have ha := sub a (Or.inl rfl)
    obtain ⟨T,st,ft,et,inc,cl⟩ := ih (fun _ m => sub _ (Or.inr m))
    refine ⟨T ∪ (fun x => a ∆ x) '' T,?_,ft.union (ft.image _),Or.inl et,?_,?_⟩
    · rintro x (hx | ⟨y,hy,rfl⟩)
      · exact st x hx
      · exact mask_xor h ha (st y hy)
    · rintro x (rfl | hx)
      · exact Or.inr ⟨_,et,symm_empty _⟩
      · exact Or.inl (inc hx)
    · rintro x (hx | ⟨x,hx,rfl⟩) y (hy | ⟨y,hy,rfl⟩)
      · exact Or.inl (cl x hx y hy)
      · refine Or.inr ⟨_,cl x hx y hy,?_⟩
        change a ∆ (x ∆ y) = x ∆ (a ∆ y)
        rw [← symm_assoc,symm_comm a x,symm_assoc]
      · exact Or.inr ⟨_,cl x hx y hy,(symm_assoc a x y).symm⟩
      · left
        change (a ∆ x) ∆ (a ∆ y) ∈ T
        rw [symm_comm a x,symm_assoc,symm_cancel]
        exact cl x hx y hy

theorem mask_group (h : TransitiveZF M) (fin : FiniteV F) (sub : F ⊆ masks M) :
    ∃ Γ : V, Γ ⊆ masks M ∧ FiniteV Γ ∧ ∅ ∈ Γ ∧ F ⊆ Γ ∧
      ∀ g ∈ Γ, ∀ a ∈ Γ, g ∆ a ∈ Γ := by
  obtain ⟨T,st,ft,et,inc,cl⟩ := close_masks h fin (fun _ ha => sub ha)
  obtain ⟨Γ,_,e⟩ := finite_collection h ft (fun _ ha => (mem_masks.mp (st _ ha)).1)
  refine ⟨Γ,fun _ hg => st _ ((e _).mp hg),?_,(e _).mpr et,
    fun _ hf => (e _).mpr (inc hf),?_⟩
  · exact ft.subset fun _ hg => (e _).mp hg
  · exact fun g hg a ha => (e _).mpr (cl g ((e _).mp hg) a ((e _).mp ha))

theorem mask_group_mem (h : TransitiveZF M) (fin : FiniteV Γ) (sub : Γ ⊆ masks M) :
    Γ ∈ M :=
  finiteV_mem h fin (fun _ hg => (mem_masks.mp (sub hg)).1)

end Idempotent_Ultrafilters.Universe.Mass
