module

public import Idempotent_Ultrafilters.UniverseBase
public import Idempotent_Ultrafilters.UniverseProduct

/-!
# Definable domains and unions of chains of internal filters

An internal chain has an internal union. Stability persists because the
trace with respect to a member of the chain is contained in the trace
with respect to the union, and the latter is itself an internal real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem base_max_domain (h : TransitiveZF M) {P : Mixed.Family → Prop}
    (hp : Definable M (fun v : Env 1 => P (FilterTest.members (v 0)))) :
    ∃ A ∈ M, ∀ x, x ∈ A ↔ x ∈ M ∧ ∃ F, family F = x ∧ FreeBase (reals M) F ∧ P F := by
  obtain ⟨a,ha,he⟩ := h.power _ (reals_mem h)
  obtain ⟨A,hA,hx⟩ := ((freeBase h (first M 0)).and hp).separate h ha
  refine ⟨A,hA,fun x => ?_⟩
  rw [hx,he]
  constructor
  · rintro ⟨⟨hm,_⟩,⟨F,rfl,hf⟩,e⟩
    exact ⟨hm,F,rfl,hf,by simpa only [FilterTest.members_family] using e⟩
  · rintro ⟨hm,F,rfl,hf,e⟩
    exact ⟨⟨hm,family_sub.mpr hf.subset⟩,⟨F,rfl,hf⟩,
      by simpa only [FilterTest.members_family] using e⟩

private theorem chain_base (h : TransitiveZF M) {C : V} (hc : C ∈ M)
    (hne : ∃ x, x ∈ C) (hlin : ∀ x ∈ C, ∀ y ∈ C, x ⊆ y ∨ y ⊆ x)
    (hall : ∀ x ∈ C, ∃ F, family F = x ∧ FreeBase (reals M) F) :
    ∃ F, family F = ZFSet.sUnion C ∧ FreeBase (reals M) F ∧
      ∀ A, A ∈ F ↔ ∃ G, family G ∈ C ∧ A ∈ G := by
  let F : Mixed.Family := {A | ∃ G, family G ∈ C ∧ A ∈ G}
  have eq : family F = ZFSet.sUnion C := by
    apply ZFSet.ext
    intro z
    rw [mem_family_iff,ZFSet.mem_sUnion]
    constructor
    · rintro ⟨A,⟨G,hg,ha⟩,rfl⟩
      exact ⟨family G,hg,mem_family.mpr ha⟩
    · rintro ⟨x,hx,hz⟩
      obtain ⟨G,rfl,_⟩ := hall x hx
      obtain ⟨A,ha,rfl⟩ := mem_family_iff.mp hz
      exact ⟨A,⟨G,hx,ha⟩,rfl⟩
  have base (G) (hg : family G ∈ C) : FreeBase (reals M) G := by
    obtain ⟨H,e,hh⟩ := hall _ hg
    rwa [← family_inj e]
  obtain ⟨x,hx⟩ := hne
  obtain ⟨K,rfl,hk⟩ := hall x hx
  have hm : family F ∈ M := eq.symm ▸ h.unions C hc
  refine ⟨F,eq,⟨domain h hm,⟨K,hx,hk.univ⟩,?_,?_,?_,fun n => ⟨K,hx,hk.tails n⟩⟩,
    fun _ => Iff.rfl⟩
  · rintro ⟨G,hg,he⟩
    exact (base G hg).empty he
  · rintro A B ⟨G,hg,ha⟩ hb e
    exact ⟨G,hg,(base G hg).upward ha hb e⟩
  · rintro A B ⟨G,hg,ha⟩ ⟨H,hh,hb⟩
    rcases hlin _ hg _ hh with e | e
    · exact ⟨H,hh,(base H hh).inter (family_sub.mp e ha) hb⟩
    · exact ⟨G,hg,(base G hg).inter ha (family_sub.mp e hb)⟩

theorem stable_chain (h : TransitiveZF M) {C : V} (hc : C ∈ M)
    (hne : ∃ x, x ∈ C) (hlin : ∀ x ∈ C, ∀ y ∈ C, x ⊆ y ∨ y ⊆ x)
    (hall : ∀ x ∈ C, ∃ F, family F = x ∧ FreeBase (reals M) F ∧ Stable F) :
    ∃ F, family F = ZFSet.sUnion C ∧ FreeBase (reals M) F ∧ Stable F := by
  obtain ⟨F,eq,hf,he⟩ := chain_base h hc hne hlin (fun x e => by
    obtain ⟨G,a,b,_⟩ := hall x e
    exact ⟨G,a,b⟩)
  refine ⟨F,eq,hf,fun A ha => ?_⟩
  have hm : family F ∈ M := eq.symm ▸ h.unions C hc
  obtain ⟨G,hg,hA⟩ := (he A).mp ha
  obtain ⟨H,e,_,hs⟩ := hall _ hg
  have sub : G ⊆ F := fun B hb => (he B).mpr ⟨G,hg,hb⟩
  have st : Stable G := family_inj e ▸ hs
  exact hf.upward (sub (st A hA)) (trace_mem h hm (hf.subset ha)) (fun _ hx => sub hx)

theorem extension_chain (h : TransitiveZF M) {C : V} {W : Mixed.Family} (hc : C ∈ M)
    (hne : ∃ x, x ∈ C) (hlin : ∀ x ∈ C, ∀ y ∈ C, x ⊆ y ∨ y ⊆ x)
    (hall : ∀ x ∈ C, ∃ F, family F = x ∧ FreeBase (reals M) F ∧ W ⊆ F) :
    ∃ F, family F = ZFSet.sUnion C ∧ FreeBase (reals M) F ∧ W ⊆ F := by
  obtain ⟨F,eq,hf,he⟩ := chain_base h hc hne hlin (fun x e => by
    obtain ⟨G,a,b,_⟩ := hall x e
    exact ⟨G,a,b⟩)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨G,rfl,_,hsub⟩ := hall x hx
  exact ⟨F,eq,hf,fun A ha => (he A).mpr ⟨G,hx,hsub ha⟩⟩

end Idempotent_Ultrafilters.Universe
