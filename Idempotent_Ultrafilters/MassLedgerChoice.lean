module

public import Idempotent_Ultrafilters.MassLedgerApprox

/-! # An internal selector before any external enumeration -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit Collapse RelativeL
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {H B D : V} {d : Model N}

set_option synthInstance.maxSize 512

namespace Local

open System.GroundMass Indexing
open scoped symmDiff

variable (d) (q : Syntax N d.B)

theorem graph :
    ∃ G ∈ N, Functional G ∧ ∀ (t : Member d.B) (m k : ℕ),
      ZFSet.pair (keyAt t.val m k) (result d q t.val m k) ∈ G := by
  let F (u : V) :=
    result d q (leftPart u) (num (leftPart (rightPart u))) (num (rightPart (rightPart u)))
  have h := d.model
  have t : Term N (fun u : Env 1 => F (u 0)) := by
    have p := first N 0
    have rest := p.rightPart h
    exact result_term d q (p.leftPart h) ((rest.leftPart h).num h) ((rest.rightPart h).num h)
  have f : Term N (fun u : Env 1 => ZFSet.pair (u 0) (F (u 0))) := (first N 0).pair t h
  obtain ⟨G,mG,eG⟩ := f.image h ((Term.param d.mb).product
    ((Term.param h.infinity).product (Term.param h.infinity) h) h |>.closed Fin.elim0
    (fun i => Fin.elim0 i))
  refine ⟨G,mG,?_,?_⟩
  · intro a b c u v
    obtain ⟨x,_,e⟩ := (eG _).mp u
    obtain ⟨y,_,r⟩ := (eG _).mp v
    simp only [ZFSet.pair_inj] at e r
    grind
  intro t m k
  exact (eG _).mpr ⟨_,ZFSet.pair_mem_prod.mpr ⟨t.property,
    ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega m,nat_mem_omega k⟩⟩,
    by simp [F,keyAt]⟩

variable {μ : ProbabilityMeasure (Signals N B)}

theorem simultaneous (h : TransitiveZF N) (hc : InternalChoice N) (hm : N.Countable)
    (mb : B ∈ N) (g : Ground N B μ) (p : Syntax N B) :
    let f := fun (t : Member B) (x : Signals N B) =>
      (Sum.elim (fun w => x (.inl (numbers w))) (fun j =>
        Syntax.lookup (origin h) x (if j = 0 then t.val else readAt (p.input t.val) (j-1)))) ∘
          Dyadic.weave numbers
    ∃ G ∈ N, Functional G ∧ ∀ (t : Member B) (m k : ℕ), ∃ u,
      ZFSet.pair (keyAt t.val m k) u ∈ G ∧
      u ∈ System.GroundMass.tables N ∧ FiniteV (leftPart u) ∧ IsClopen (table u) ∧
      IsClopen (f t ⁻¹' table u) ∧
      μ.toMeasure.real ((f t ⁻¹' table u) ∆
        {x | p.test (origin h) t m x = x (.inr (origin h,t))}) < (1/2 : ℝ) ^ k := by
  intro f
  obtain ⟨w,hw,z,law⟩ := g.present h hc hm mb
  let d : Model N := ⟨h,hc,B,mb,w,hw⟩
  obtain ⟨G,mG,funG,ok⟩ := graph d p
  refine ⟨G,mG,funG,fun t m k => ?_⟩
  obtain ⟨mu,fu,b⟩ := estimate d p z t m k
  let u := result d p t.val m k
  have b₁ : IsClopen (table u) := clopen fu
  refine ⟨u,ok t m k,mu,fu,b₁,b₁.preimage (continuous d p t),?_⟩
  have eq : {x | p.test (origin h) t m x = x (.inr (origin h,t))} =
      f t ⁻¹' request d p t m := Set.ext fun x => (request_iff d p t m x).symm
  have a := (Law.Cube.measurable b₁).symmDiff (request_measurable d p t m)
  have mf : Measurable (f t) := Measurable.of_eval fun i =>
    measurable_to_bool (Law.Cube.measurable
      ((isClopen_discrete {true}).preimage ((continuous_apply i).comp (continuous d p t))))
  rw [eq,← preimage_symmDiff,← law,measureReal_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply z.raw_measurable (mf a)]
  exact b

end Local

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
