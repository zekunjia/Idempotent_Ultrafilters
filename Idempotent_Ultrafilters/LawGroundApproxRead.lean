module

public import Idempotent_Ultrafilters.LawGroundApproxChoice

/-! # Exact and approximate readings on a given sequence of local wires -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

open scoped symmDiff
open Law.Cube

variable {d : System N W v R} {s t D : V} {X : Sheet d.B → ℕ → Bool}
  {A B : Set (Sheet d.B)}

def Displays (d : System N W v R) (D : V) (X : Sheet d.B → ℕ → Bool) :=
  ∀ i, d.Visible (constant (readAt D i)) {y | X y i = true}

theorem Displays.continuous (h : Displays d D X) : Continuous X := by
  apply continuous_pi
  intro i
  rw [continuous_bool_rng true]
  exact (h i).clopen

theorem Displays.visible (h : Displays d D X) (ht : FiniteV (leftPart t)) :
    d.Visible (constant (expose d D t)) (X ⁻¹' table t) := by
  let f (x : V) (i : ℕ) := Decidable.decide (x ∈ readAt D i)
  have eq : expose d D t = ZFSet.sep (fun x => f x ∈ table t) d.stage.X := by
    ext x
    simp only [expose,table,trace,f,decide_eq_true_eq,mem_ofPred_eq]
  have valid (i) : ZFSet.sep (fun x => f x i = true) d.stage.X ∈ d.stage.C := by
    have v := (h i).event.2.2.1 0
    rw [readAt_constant] at v
    have e : ZFSet.sep (fun x => f x i = true) d.stage.X = readAt D i := by
      ext x
      simp only [f,ZFSet.mem_sep,decide_eq_true_eq]
      exact and_iff_right_of_imp (fun hx => d.stage.alg.sub _ v hx)
    rw [e]
    exact v
  refine ⟨d.stage.constant_event (eq.symm ▸ d.stage.alg.clopen f valid _ (clopen ht)),
    (clopen ht).preimage h.continuous,?_⟩
  intro i x hx
  have hx' : x ∈ d.stage.X := hx
  have r : X (read N d.H d.B i x) = f x := by
    funext j
    unfold f
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    simpa only [readAt_constant,mem_ofPred_eq] using (h j).readout i x hx
  rw [mem_preimage,r,readAt_constant,eq,ZFSet.mem_sep,and_iff_right hx']

theorem toggle_meaning (a : d.Meaning s A) (b : d.Meaning t B) :
    d.Meaning (toggle s t) (A ∆ B) :=
  (a.diff b).join (b.diff a)

theorem Displays.cost (h : Displays d D X) (ht : FiniteV (leftPart t)) (a : d.Meaning s A) :
    mass d.stage.C d.w (toggle (constant (expose d D t)) s) =
      d.law.toMeasure.real ((X ⁻¹' table t) ∆ A) := by
  have e := toggle_meaning (h.visible ht).meaning a
  exact e.event.2.mass_eq.trans e.volume_eq.symm

theorem Displays.approximates (h : Displays d D X) (mD : D ∈ N)
    {U : Set (ℕ → Bool)} (hu : MeasurableSet U) (a : d.Meaning s (X ⁻¹' U)) (k : ℕ) :
    let t := select d D s k
    t ∈ tables N ∧ FiniteV (leftPart t) ∧
      d.law.toMeasure.real (X ⁻¹' (table t ∆ U)) < (1/2 : ℝ) ^ k := by
  have m : Measurable X := Measurable.of_eval fun i =>
    measurable_to_bool (Law.Cube.measurable (h i).clopen)

  have ag : Agree d.law X d.law X := Agree.of_map_eq m m rfl
  obtain ⟨c,rfl⟩ := Event.exists_code hu
  obtain ⟨J,S,err,_⟩ := ag.approximate c (ENNReal.ofReal_pos.mpr (tolerance_pos k))
  obtain ⟨u,mu,fu,eq⟩ := from_table d.model J S
  have r := (ENNReal.toReal_lt_toReal (ne_of_lt (err.trans_le le_top)) ENNReal.ofReal_ne_top).mpr err
  rw [ENNReal.toReal_ofReal (tolerance_pos k).le,← c.preimage,← Event.preimage,
    ← eq] at r
  have e : u ∈ choices d D s k := ZFSet.mem_sep.mpr ⟨mu,fu,by rw [h.cost fu a]; exact r⟩
  obtain ⟨mt,ft,et⟩ := ZFSet.mem_sep.mp (selected d mD a.event.1 ⟨u,e⟩)
  refine ⟨mt,ft,?_⟩
  rw [h.cost ft a] at et
  rw [preimage_symmDiff]
  exact et.trans (tolerance_lt k)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
