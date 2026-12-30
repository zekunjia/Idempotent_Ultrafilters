module

public import Idempotent_Ultrafilters.LawGroundMass

/-! # One ground table of lower cuts for arbitrary countable blocks -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

open Law.Cube

variable (d : System N W v R)

noncomputable def blocks := internalPower N (ZFSet.prod ZFSet.omega d.B)

theorem blocks_mem : blocks d ∈ N :=
  internalPower_mem d.model (((Term.param d.model.infinity).product (Term.param d.labels_mem)
    d.model).closed Fin.elim0 (fun i => Fin.elim0 i))

variable (a : ℕ → Member d.B)

theorem labels_mem (ma : labels d a ∈ N) : labels d a ∈ blocks d := by
  refine mem_internalPower.mpr ⟨ma,?_⟩
  intro z hz
  obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega _,(a i).property⟩

def BelowCut (w : V) : Prop :=
  ∃ x ∈ N, Computes d (leftPart (leftPart w)) (rightPart (leftPart w)) x ∧
    frac (num (leftPart (rightPart (rightPart w)))) (num (rightPart (rightPart (rightPart w)))) <
      mass d.stage.C d.w (readAt x (num (leftPart (rightPart w))))

theorem below_def {k : ℕ} {w : Env k → V} (hw : Term N w) :
    Definable N fun u => BelowCut d (w u) := by
  have h := d.model
  apply Hierarchy.exValue
  have t := hw.weaken.leftPart h
  have s := hw.weaken.rightPart h
  have x := first N k
  have q := s.rightPart h
  have ev := x.readAt ((s.leftPart h).num h) h
  exact (computes_def d (t.leftPart h) (t.rightPart h) x).and
    ((mass_internal h d.stage.alg d.charge ev).lower id
      ((q.leftPart h).num h) ((q.rightPart h).num h))

noncomputable def ledger := ZFSet.sep (BelowCut d)
  (ZFSet.prod (ZFSet.prod (blocks d) (pool N))
    (ZFSet.prod ZFSet.omega (ZFSet.prod ZFSet.omega ZFSet.omega)))

theorem ledger_mem : ledger d ∈ N := by
  have h := d.model
  have w := Term.param (n := 0) h.infinity
  have t := (Term.param (blocks_mem d)).product (Term.param (pool_mem h)) h (k := 0)
  exact ((t.product (w.product (w.product w h) h) h).comprehend h (fun _ => BelowCut d)
    (below_def d (first N 0))).closed Fin.elim0 (fun i => Fin.elim0 i)

noncomputable def key (b p : V) (i m n : ℕ) :=
  ZFSet.pair (ZFSet.pair b p) (ZFSet.pair (nat i) (ZFSet.pair (nat m) (nat n)))

theorem price (ma : labels d a ∈ N) (P : Program N) (i m n : ℕ) :
    key (labels d a) P.raw i m n ∈ ledger d ↔ frac m n <
      d.law.toMeasure.real (sample numbers.toEmbedding a ⁻¹' body P i) := by
  have k := ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
    ⟨labels_mem d a ma,code_mem d.model P.inside⟩,ZFSet.pair_mem_prod.mpr
      ⟨nat_mem_omega i,ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega m,nat_mem_omega n⟩⟩⟩
  have eq {x : V} (mx : x ∈ N) (e : Computes d (labels d a) P.raw x) :
      mass d.stage.C d.w (readAt x i) =
        d.law.toMeasure.real (sample numbers.toEmbedding a ⁻¹' body P i) := by
    have h := meaning d P a mx e i
    exact h.event.2.mass_eq.trans h.volume_eq.symm
  rw [ledger,ZFSet.mem_sep]
  refine (and_iff_right k).trans ?_
  simp only [BelowCut,key,leftPart_pair,rightPart_pair,num_nat]
  constructor
  · rintro ⟨x,mx,e,t⟩
    rwa [← eq mx e]
  · obtain ⟨x,mx,e⟩ := computes d ma P.inside P.founded
    exact fun t => ⟨x,mx,e,by rwa [eq mx e]⟩

/-- Comparing with an arbitrary outer interpretation requires only the
finite-dimensional distributions. The left side is membership in a
fixed set of the ground model, independent of the outer interpretation. -/
theorem absolute (ma : labels d a ∈ N) {Ω : Type*} [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {Y : Ω → Law.Sample}
    (ag : Agree d.law (pack ∘ sample numbers.toEmbedding a) ν (pack ∘ Y))
    (P : Program N) (i m n : ℕ) :
    key (labels d a) P.raw i m n ∈ ledger d ↔
      frac m n < ν.toMeasure.real (Y ⁻¹' body P i) := by
  have e : d.law.toMeasure (sample numbers.toEmbedding a ⁻¹' body P i) =
      ν.toMeasure (Y ⁻¹' body P i) :=
    ag.measure (unpack_measurable (measurable P i))
  rw [price d a ma,measureReal_def,e,measureReal_def]

open Circuit.LiteralCharge in
theorem literal (hm : N.Countable) (hv : univ ∈ v)
    (f : ℕ → Position N) (mf : labels d (Position.label d ∘ f) ∈ N)
    (P : Program N) (i m n : ℕ) :
    key (labels d (Position.label d ∘ f)) P.raw i m n ∈ ledger d ↔
      frac m n < (LiteralCharge.law d).toMeasure.real (observe d f ⁻¹' body P i) := by
  apply absolute d _ mf _ P i m n
  apply Agree.of_map_eq (pack_measurable.comp (sample_measurable _ _))
    (pack_measurable.comp (observe_measurable d f))
  rw [← map_map _ pack_measurable (sample_measurable _ _),
    ← map_map _ pack_measurable (observe_measurable d f),marginal d f hm hv]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
