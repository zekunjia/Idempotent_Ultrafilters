module

public import Idempotent_Ultrafilters.MassLedgerInput
public import Idempotent_Ultrafilters.MassLedgerProjection
public import Idempotent_Ultrafilters.MassLedgerMeaning
public import Idempotent_Ultrafilters.LawGroundBlock

/-! # A common ground price table for arbitrary programs and blocks of signals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit
open scoped Classical

set_option synthInstance.maxSize 512

variable {N : Set V} {B : V} {d : Model N} {μ : ProbabilityMeasure (Signals N B)}

namespace Price

noncomputable def labels (t : ℕ → Member B) := omegaGraph fun j => (t j).val

/-- A constant circuit places any specified program output at the origin.
Its arguments are precisely the doubled block used by `GroundMass.body`. -/
theorem gate (z : Realization d) (t : ℕ → Member d.B) (mt : labels t ∈ N)
    (P : Program N) (i : ℕ) :
    z.Meaning (d.output ∅ (labels t) P.raw i)
      (z.raw ⁻¹' (Indexing.project d.model t ⁻¹' System.GroundMass.body P i)) := by
  let h := d.model
  let q : Syntax N d.B := {
    prog := fun _ => P.raw
    input := fun _ => labels t
    out := fun _ _ => i
    prog_term := fun _ => Term.param P.inside
    input_term := fun _ => Term.param mt
    out_term := fun _ _ => Layout.constant h _
    compiled := fun _ => ⟨P,rfl⟩ }
  have eq : q.program (t 0) = P := Program.raw_inj (q.program_eq (t 0))
  have a := z.at_test q (origin h) (t 0) 0
  simp only [Model.test,leftPart_pair,rightPart_pair] at a
  apply a.congr
  refine Eventually.of_forall fun y => ?_
  simp only [mem_ofPred_eq,Syntax.test,eq,decide_eq_true_eq,mem_preimage,System.GroundMass.body]
  have e : q.arguments (origin h) (t 0) (z.raw y) =
      Layout.External.spread (Indexing.project h t (z.raw y)) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [Syntax.arguments,Syntax.shifted,origin,Layout.External.spread,Indexing.project]
    · change Syntax.lookup (origin h) (z.raw y) (readAt (labels t) (j/2)) =
        z.raw y (.inr (origin h,t (j/2)))
      rw [labels,readAt_graph,Syntax.lookup,dite_eq_left (t _).property]
  rw [e]

variable (d)

noncomputable def blocks := internalPower N (ZFSet.prod ZFSet.omega d.B)

theorem blocks_mem : blocks d ∈ N :=
  internalPower_mem d.model (((Term.param d.model.infinity).product (Term.param d.mb)
    d.model).closed Fin.elim0 (fun i => Fin.elim0 i))

theorem labels_mem {t : ℕ → Member d.B} (mt : labels t ∈ N) : labels t ∈ blocks d := by
  refine mem_internalPower.mpr ⟨mt,?_⟩
  intro z hz
  obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega _,(t i).property⟩

def BelowCut (w : V) : Prop :=
  frac (num (leftPart (rightPart (rightPart w)))) (num (rightPart (rightPart (rightPart w)))) <
    mass d.stage.C d.w (d.output ∅ (leftPart (leftPart w)) (rightPart (leftPart w))
      (num (leftPart (rightPart w))))

theorem below_def {k : ℕ} {w : Env k → V} (hw : Term N w) :
    Definable N fun u => BelowCut d (w u) := by
  have h := d.model
  have t := hw.leftPart h
  have s := hw.rightPart h
  have q := s.rightPart h
  have ev := d.output_term (Term.param h.empty) (t.leftPart h) (t.rightPart h)
    ((s.leftPart h).num h)
  exact (mass_internal h d.stage.alg d.charge ev).lower id
    ((q.leftPart h).num h) ((q.rightPart h).num h)

noncomputable def ledger := ZFSet.sep (BelowCut d)
  (ZFSet.prod (ZFSet.prod (blocks d) (pool N))
    (ZFSet.prod ZFSet.omega (ZFSet.prod ZFSet.omega ZFSet.omega)))

theorem ledger_mem : ledger d ∈ N := by
  have h := d.model
  have w := Term.param (n := 0) h.infinity
  have t := (Term.param (blocks_mem d)).product (Term.param (pool_mem h)) h (k := 0)
  exact ((t.product (w.product (w.product w h) h) h).comprehend h (fun _ => BelowCut d)
    (below_def d (first N 0))).closed Fin.elim0 (fun i => Fin.elim0 i)

variable {d}

theorem price (z : Realization d) (t : ℕ → Member d.B) (mt : labels t ∈ N)
    (P : Program N) (i m n : ℕ) :
    System.GroundMass.key (labels t) P.raw i m n ∈ ledger d ↔
      frac m n < (z.law.map z.raw).toMeasure.real
        (Indexing.project d.model t ⁻¹' System.GroundMass.body P i) := by
  have k := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
    ⟨labels_mem d mt,code_mem d.model P.inside⟩,ZFSet.pair_mem_prod.mpr
      ⟨nat_mem_omega i,ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega m,nat_mem_omega n⟩⟩⟩
  rw [ledger,ZFSet.mem_sep]
  refine (and_iff_right k).trans ?_
  simp only [BelowCut,System.GroundMass.key,leftPart_pair,rightPart_pair,num_nat]
  have u := gate z t mt P i
  have s : Stream d.stage.C d.w (d.output ∅ (labels t) P.raw i) := u.event.2
  rw [s.mass_eq,← u.volume_eq,measureReal_def,measureReal_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply z.raw_measurable
      ((System.GroundMass.measurable P i).preimage (Indexing.project_measurable d.model))]

end Price

/-- The ledger is chosen before the coordinate sequence and the program. -/
theorem Ground.program_prices (g : Ground N B μ) (h : TransitiveZF N) (hc : InternalChoice N)
    (hm : N.Countable) (mb : B ∈ N) :
    ∃ L ∈ N, ∀ t : ℕ → Member B, Price.labels t ∈ N → ∀ (P : Program N) (i m n : ℕ),
      System.GroundMass.key (Price.labels t) P.raw i m n ∈ L ↔
        frac m n < μ.toMeasure.real (Indexing.project h t ⁻¹' System.GroundMass.body P i) := by
  obtain ⟨w,hw,z,e⟩ := g.present h hc hm mb
  let d : Model N := ⟨h,hc,B,mb,w,hw⟩
  refine ⟨Price.ledger d,Price.ledger_mem d,fun t mt P i m n => ?_⟩
  rw [← e]
  exact Price.price z t mt P i m n

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
