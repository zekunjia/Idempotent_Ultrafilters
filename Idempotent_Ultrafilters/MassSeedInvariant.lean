module

public import Idempotent_Ultrafilters.MassBoardAction

/-! # Stationarity forces invariance of the initial charge

An active event uses only finitely many seed digits and translated answers.
Those coordinates of the board have an exact reading at every stage,
so no convergence or readiness of the auxiliary rows is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter
open scoped Classical

variable {M : Set V} {H B A : V} {w : V → ℝ} {μ : ProbabilityMeasure (Board M B)}

private theorem active_bit (h : TransitiveZF M) (sub : B ⊆ H) {a : V} (ha : a ∈ coords M B) :
    ∃ p : Member (masks M) × Coord B, ∀ i, ∀ x ∈ world M H,
      board M H B i x p = true ↔ a ∈ x := by
  rcases mem_coords.mp ha with ⟨n,rfl⟩ | ⟨g,hg,t,ht,rfl⟩
  · refine ⟨(origin h,.inl n),fun i x hx => ?_⟩
    simp only [board,origin,turn_empty hx,read,decide_eq_true_eq]
  · refine ⟨(⟨g,hg⟩,.inr (⟨t,ht⟩,none)),fun i x _ => ?_⟩
    simp only [board,read,decide_eq_true_eq,pair_turn (empty_mask h) (sub ht),symm_empty]

theorem active_clopen (h : TransitiveZF M) (mh : H ∈ M) (sub : B ⊆ H)
    (ha : A ∈ active M H B) :
    ∃ U : Set (Board M B), IsClopen U ∧
      ∀ i, ∀ x ∈ world M H, board M H B i x ∈ U ↔ x ∈ A := by
  obtain ⟨F,sf,fin,dep⟩ := finite_support h (coords_mem h mh) ha
  have : Finite (Member F) := fin.to_subtype
  choose p bit using fun j : Member F => active_bit h sub (ZFSet.mem_inter.mp (sf j.property)).1
  let view (b : Board M B) (j : Member F) := b (p j)
  let C := {u : Member F → Bool | ∃ y ∈ A, ∀ j, u j = true ↔ j.val ∈ y}
  refine ⟨view ⁻¹' C,(isClopen_discrete C).preimage
    (continuous_pi fun j => continuous_apply _),fun i x hx => ?_⟩
  change (∃ y ∈ A, ∀ j, board M H B i x (p j) = true ↔ j.val ∈ y) ↔ _
  constructor
  · rintro ⟨y,hy,e⟩
    refine (dep x hx y ((mem_cylinder.mp (mem_supported.mp ha).1).2.1 hy) ?_).mpr hy
    ext a
    rw [ZFSet.mem_inter,ZFSet.mem_inter]
    exact and_congr_left fun m => (bit ⟨a,m⟩ i x hx).symm.trans (e ⟨a,m⟩)
  · exact fun ax => ⟨x,ax,fun j => bit j i x hx⟩

theorem Reads.fixed_price (r : Reads M H B w μ) {U : Set (Board M B)} (cl : IsClopen U)
    (sub : A ⊆ world M H) (eq : ∀ i, ∀ x ∈ world M H, board M H B i x ∈ U ↔ x ∈ A) :
    w A = μ.val.real U := by
  have fixed (i) : ZFSet.sep (fun x => board M H B i x ∈ U) (world M H) = A := by
    ext x
    rw [ZFSet.mem_sep]
    exact ⟨fun a => (eq i x a.1).mp a.2,fun a => ⟨sub a,(eq i x (sub a)).mpr a⟩⟩
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (.of_forall fun i => congrArg w (fixed i).symm)) (r U cl)

/-- Stationarity of the joint board, not just equality of the individual
marginals, gives translation invariance on the entire active algebra. -/
theorem Reads.invariant (r : Reads M H B w μ) (h : TransitiveZF M) (mh : H ∈ M)
    (sub : B ⊆ H) (stationary : ∀ a : Member (masks M), μ.map (move h a) = μ) :
    Invariant M H B w := by
  intro g hg A ha
  let a : Member (masks M) := ⟨g,hg⟩
  obtain ⟨U,cl,eq⟩ := active_clopen h mh sub ha
  have p := r.fixed_price cl (mem_cylinder.mp (mem_supported.mp ha).1).2.1 eq
  have q : w (inverse (world M H) (turn M H g) A) = μ.val.real (move h a ⁻¹' U) := by
    apply r.fixed_price (cl.preimage (move_continuous h a)) (fun _ e => (mem_inverse.mp e).1)
    intro i x hx
    rw [mem_preimage,move_board,mem_inverse,and_iff_right hx]
    exact eq i _ (turn_into h mh hg x hx)
  have m : Measurable (move (B := B) h a) := Measurable.of_eval fun _ => measurable_pi_apply _
  have same : μ.val.map (move h a) = μ.val := congrArg Subtype.val (stationary a)
  rw [p,q,measureReal_def,← Measure.map_apply m (Law.Cube.measurable cl),same,measureReal_def]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
