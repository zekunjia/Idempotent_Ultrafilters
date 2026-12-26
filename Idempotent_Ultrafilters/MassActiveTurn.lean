module

public import Idempotent_Ultrafilters.MassActive
public import Idempotent_Ultrafilters.MassSymmetry

/-! # Active events and invariance under the mask action -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName
open scoped symmDiff

variable {M : Set V} {H B D g A : V} {n : ℕ}

theorem coords_mono (M : Set V) (sub : B ⊆ D) : coords M B ⊆ coords M D := by
  intro z hz
  rcases mem_coords.mp hz with ⟨i,rfl⟩ | ⟨a,ha,b,hb,rfl⟩
  · exact nat_coords M D i
  · exact pair_coords ha (sub hb)

theorem active_mono (M : Set V) (H : V) (sub : B ⊆ D) :
    active M H B ⊆ active M H D :=
  supported_mono (coords_mono M sub)

theorem turn_active (h : TransitiveZF M) (mh : H ∈ M) (sub : B ⊆ H)
    (hg : g ∈ masks M) (ha : A ∈ active M H B) :
    inverse (world M H) (turn M H g) A ∈ active M H B := by
  obtain ⟨ca,da⟩ := mem_supported.mp ha
  refine mem_supported.mpr ⟨turn_cylinder h mh hg _ ca,?_⟩
  intro x hx y hy eq
  rw [mem_inverse,mem_inverse,and_iff_right hx,and_iff_right hy]
  apply da _ (turn_into h mh hg x hx) _ (turn_into h mh hg y hy)
  have same (z : V) (hz : z ∈ coords M B) : z ∈ x ↔ z ∈ y := by
    have e : z ∈ x ∩ coords M B ↔ z ∈ y ∩ coords M B := by rw [eq]
    simpa only [ZFSet.mem_inter,and_iff_left hz] using e
  ext z
  rw [ZFSet.mem_inter,ZFSet.mem_inter]
  apply and_congr_left
  intro hz
  rcases mem_coords.mp hz with ⟨i,rfl⟩ | ⟨a,ha,b,hb,rfl⟩
  · rw [nat_turn,nat_turn,mem_symm,mem_symm,same _ (nat_coords M B i)]
  · rw [pair_turn ha (sub hb),pair_turn ha (sub hb)]
    exact same _ (pair_coords (mask_xor h hg ha) hb)

theorem active_term (h : TransitiveZF M) (mh : H ∈ M) {b : Env n → V} (hb : Term M b) :
    Term M fun v => active M H (b v) :=
  supported_term h (Term.param (coords_mem h mh)) (coords_term h hb)

theorem inverse_turn_term (h : TransitiveZF M) (mh : H ∈ M)
    {g a : Env n → V} (hg : Term M g) (ha : Term M a) :
    Term M fun v => inverse (world M H) (turn M H (g v)) (a v) :=
  (Term.param (world_mem h mh)).comprehend h (fun v x => turn M H (g v) x ∈ a v)
    ((turn_term h (Term.param mh) hg.weaken (first M n)).mem ha.weaken)

namespace Invariant

theorem test (h : TransitiveZF M) (mh : H ∈ M) {g a c : Env n → V}
    (hg : Term M g) (ha : Term M a) (hc : Term M c) :
    Definable M fun v =>
      tableWeight (world M H) (c v) (inverse (world M H) (turn M H (g v)) (a v)) =
      tableWeight (world M H) (c v) (a v) :=
  (tableWeight_family h (world_mem h mh) hc (inverse_turn_term h mh hg ha)).eq
    (tableWeight_family h (world_mem h mh) hc ha) h

theorem at_def (h : TransitiveZF M) (mh : H ∈ M) {g b c : Env n → V}
    (hg : Term M g) (hb : Term M b) (hc : Term M c) :
    Definable M fun v => ∀ A ∈ active M H (b v),
      tableWeight (world M H) (c v) (inverse (world M H) (turn M H (g v)) A) =
      tableWeight (world M H) (c v) A := by
  apply Tower.ball h (active_term h mh hb)
  exact test h mh hg.weaken (first M n) hc.weaken

theorem definable (h : TransitiveZF M) (mh : H ∈ M) {b c : Env n → V}
    (hb : Term M b) (hc : Term M c) :
    Definable M fun v => Invariant M H (b v) (tableWeight (world M H) (c v)) := by
  unfold Invariant
  apply Tower.ball h (Term.param (masks_mem h))
  exact at_def h mh (first M n) hb.weaken hc.weaken

theorem point_closed (h : TransitiveZF M) (mh : H ∈ M) (hg : g ∈ masks M) (ma : A ∈ M) :
    Closed M (world M H) (fun w => w (inverse (world M H) (turn M H g) A) = w A) :=
  Closed.eq (Endomap.closed (inverse_internal h (world_mem h mh) (turn_map h mh hg)) ma) ma

theorem closed (h : TransitiveZF M) (mh : H ∈ M) (hg : g ∈ masks M) :
    Closed M (world M H)
      (fun w => ∀ A ∈ active M H B, w (inverse (world M H) (turn M H g) A) = w A) := by
  apply Closed.ball
  exact fun _ ha => point_closed h mh hg (mem_cylinder.mp (mem_supported.mp ha).1).1

/-- Finite groups of translations admit an invariant average. Here the
charge begins concentrated on the empty assignment. Compactness only
uses ground arguments, so the conclusion concerns every ground event. -/
theorem full (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M) :
    ∃ w, Charge M (world M H) w ∧
      ∀ g ∈ masks M, ∀ A ∈ M, w (inverse (world M H) (turn M H g) A) = w A := by
  have mx := world_mem h mh
  apply compact (P := fun g w => ∀ A ∈ M, w (inverse (world M H) (turn M H g) A) = w A)
    h hc (masks_mem h) mx
  · intro g hg
    apply Closed.all
    intro A
    apply Closed.all
    exact fun ma => point_closed h mh hg ma
  · intro k g c hg hcode
    exact (test h mh hg.weaken (first M k) hcode.weaken).all.congr
      fun _ _ => by simp only [drop_cons,Fin.cons_zero]
  intro F sub fin
  obtain ⟨Γ,sg,fg,eg,inc,cl⟩ := mask_group h fin sub
  have fs : FiniteV ({∅} : V) := FiniteV.empty.insert ∅
  have ms : ({∅} : V) ∈ M := finiteV_mem h fs fun _ hz => (ZFSet.mem_singleton.mp hz).symm ▸ h.empty
  have one := Charge.empirical h ms fs ⟨_,ZFSet.mem_singleton.mpr rfl⟩
  have inside : ∀ x ∈ ({∅} : V), id x ∈ world M H := by
    intro x hx
    rw [ZFSet.mem_singleton] at hx
    subst x
    exact mem_internalPower.mpr ⟨h.empty,ZFSet.empty_subset _⟩
  have start := one.push h ms (fun tx => tx) inside
  obtain ⟨w,hw,inv,_⟩ := start.average h mx fg ⟨_,eg⟩ (turn M H)
    (fun _ hg => turn_map h mh (sg hg)) (fun _ hg => turn_into h mh (sg hg))
    (fun g hg => ⟨fun j => g ∆ j,translate_bijOn cl hg,
      fun _ hj x _ => turn_comp h (sg hg) (sg hj) x⟩)
  exact ⟨w,hw,fun g hg A _ => inv g (inc hg) A⟩

theorem base (h : TransitiveZF M) (hc : InternalChoice M) (mh : H ∈ M) :
    ∃ w, Charge M (world M H) w ∧ ∀ B, Invariant M H B w := by
  obtain ⟨w,hw,inv⟩ := full h hc mh
  exact ⟨w,hw,fun _ g hg A ha => inv g hg A (mem_cylinder.mp (mem_supported.mp ha).1).1⟩

end Invariant

end Idempotent_Ultrafilters.Universe.Mass
