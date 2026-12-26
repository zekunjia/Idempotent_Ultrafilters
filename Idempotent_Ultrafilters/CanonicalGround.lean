module

public import Idempotent_Ultrafilters.Extension

/-!
# Ground names with no repeated representatives at a fixed condition

Index children by actual members, rather than by the indices of a chosen
presentation as a pre-set. This makes the tree hereditary on the ground
domain without any assumption about the size of a presentation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.ForcingName.Name

open Set

universe u

variable {P : Type u} {M : Set ZFSet.{u}} {G : Set P}

noncomputable def ground (P : Type u) : ZFSet.{u} → Name P :=
  ZFSet.mem_wf.fix fun x f =>
    ⟨Shrink.{u} x × P,Prod.snd,fun i =>
      f ((equivShrink.{u} x).symm i.1).val ((equivShrink.{u} x).symm i.1).property⟩

theorem ground_eq (x : ZFSet.{u}) :
    ground P x = ⟨Shrink.{u} x × P,Prod.snd,fun i =>
      ground P ((equivShrink.{u} x).symm i.1).val⟩ := by
  unfold ground
  rw [WellFounded.fix_eq]

theorem ground_child (x : ZFSet.{u}) :
    ∀ i, ∃ y ∈ x, (ground P x).sub i = ground P y := by
  have h (t : Name P) (hh : t = ground P x) :
      ∀ i, ∃ y ∈ x, t.sub i = ground P y := by
    rw [hh.trans (ground_eq x)]
    exact fun i => ⟨_,((equivShrink.{u} x).symm i.1).property,rfl⟩
  exact h _ rfl

theorem val_ground (hg : G.Nonempty) (x : ZFSet.{u}) : (ground P x).val G = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rw [ground_eq]
    ext z
    rw [mem_val]
    constructor
    · rintro ⟨⟨i,_⟩,_,rfl⟩
      have ht : ((equivShrink.{u} x).symm i).val ∈ x := ((equivShrink.{u} x).symm i).property
      exact (ih _ ht).symm ▸ ht
    · intro hz
      obtain ⟨p,hp⟩ := hg
      refine ⟨⟨equivShrink.{u} x ⟨z,hz⟩,p⟩,hp,?_⟩
      simpa only [Equiv.symm_apply_apply] using ih z hz

theorem ground_hc [Countable P] (h : TransitiveZF M) (hc : M.Countable)
    {x} (hx : x ∈ M) : (ground P x).HC := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have hm : Countable (x : Set ZFSet.{u}) :=
      (hc.mono (show (x : Set ZFSet.{u}) ⊆ M from fun _ e => h.transitive hx e)).to_subtype
    have : Countable (Shrink.{u} x) := (equivShrink.{u} x).symm.injective.countable
    rw [ground_eq,HC]
    exact ⟨inferInstance,fun i => ih _ ((equivShrink.{u} x).symm i.1).property
      (h.transitive hx ((equivShrink.{u} x).symm i.1).property)⟩

noncomputable def groundGeneric (e : P → ZFSet.{u}) : Name P :=
  ⟨P,id,fun p => ground P (e p)⟩

theorem val_groundGeneric (hg : G.Nonempty) (e : P → ZFSet.{u}) :
    (groundGeneric e).val G = ZFSet.range (fun p : G => e p.val) := by
  ext z
  rw [mem_val,ZFSet.mem_range]
  simp [groundGeneric,val_ground hg]

end Idempotent_Ultrafilters.ForcingName.Name
