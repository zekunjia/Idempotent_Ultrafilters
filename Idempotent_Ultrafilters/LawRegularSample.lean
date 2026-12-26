module

public import Idempotent_Ultrafilters.LawRegularCollapse
public import Idempotent_Ultrafilters.LawRegularSeparation
public import Idempotent_Ultrafilters.LawCubeJoint
public import Idempotent_Ultrafilters.Profile
public import Mathlib.Basic.Denumerable

/-!
# Two-sided compact approximation on the sample space

A bijection of the digit coordinates identifies the product with
Cantor space. A subset of the model's samples is specified by the
family of its real codes. The ordinary compact sets here are the
bodies of internal trees; they have exactly the indicated traces on
the model's reals, and are disjoint even on external branches.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName MeasureTheory Set

abbrev Index := ℕ ≃ (Words.Word ⊕ ℕ)

noncomputable def enumeration : Index := by
  let _ := Encodable.ofCountable (Words.Word ⊕ ℕ)
  let _ := Denumerable.ofEncodableOfInfinite (Words.Word ⊕ ℕ)
  exact (Denumerable.eqv (Words.Word ⊕ ℕ)).symm

def sampleDigits (e : Index) (s : Law.Sample) (i : ℕ) : Bool :=
  Law.Cube.pack s (e i)

theorem sampleDigits_continuous (e : Index) : Continuous (sampleDigits e) :=
  continuous_pi fun i => (continuous_apply (e i)).comp Law.Cube.pack_continuous

theorem sampleDigits_measurable (e : Index) : Measurable (sampleDigits e) :=
  Measurable.of_eval fun i => (measurable_pi_apply (e i)).comp Law.Cube.pack_measurable

def sampleHomeo (e : Index) : Law.Sample ≃ₜ (ℕ → Bool) where
  toFun := sampleDigits e
  invFun := fun x => Law.Cube.unpack (x ∘ e.symm)
  left_inv s := by
    have eq : sampleDigits e s ∘ e.symm = Law.Cube.pack s := by
      funext i
      simp [sampleDigits]
    change Law.Cube.unpack (sampleDigits e s ∘ e.symm) = s
    rw [eq]
    rfl
  right_inv x := by
    funext i
    have eq : ∀ z : Words.Word ⊕ ℕ,
        Law.Cube.pack (Law.Cube.unpack (x ∘ e.symm)) z = x (e.symm z) := by
      rintro (k | k) <;> rfl
    rw [sampleDigits,eq,e.symm_apply_apply]
  continuous_toFun := sampleDigits_continuous e
  continuous_invFun := Law.Cube.unpack_continuous.comp
    (continuous_pi fun z => continuous_apply (e.symm z))

def sampleCode (e : Index) (s : Law.Sample) := bits (sampleDigits e s)

def samples (e : Index) (K : Mixed.Family) : Set Law.Sample :=
  sampleDigits e ⁻¹' body K

theorem samples_compact (e : Index) (K : Mixed.Family) : IsCompact (samples e K) :=
  ((body_compact K).isClosed.preimage (sampleDigits_continuous e)).isCompact

def GoodSampleLaw (M : Set V) :=
  ∀ ν, code ν ∈ reals M → ∀ A, family A ∈ M → Weighted M A (weights ν)

def TwoCores (M : Set V) (e : Index) (ν : ProbabilityMeasure Law.Sample)
    (A : Mixed.Family) (ε : ℝ) :=
  ∃ K : Bool → Mixed.Family, (∀ b, Closed M (K b)) ∧
    (∀ b, IsCompact (samples e (K b))) ∧
    (∀ b s, sampleCode e s ∈ reals M →
      (s ∈ samples e (K b) ↔ sampleCode e s ∈ K b)) ∧
    (∀ b, ∀ X ∈ K b, X ∈ A ↔ b = true) ∧
    Disjoint (samples e (K false)) (samples e (K true)) ∧
    1 - ε < (ν : Measure Law.Sample).real (samples e (K false) ∪ samples e (K true))


variable {M W : Set V}

theorem GoodSampleLaw.cores (g : GoodSampleLaw M)
    (hm : TransitiveZF M) (hw : TransitiveZF W) (hc : InternalChoice W)
    (same : reals M = reals W) (e : Index) (ν : ProbabilityMeasure Law.Sample)
    (mv : code (ν.map (sampleDigits e)) ∈ reals M) (A : Mixed.Family)
    (ma : family A ∈ M) {ε : ℝ} (he : 0 < ε) : TwoCores M e ν A ε := by
  obtain ⟨K,k,sign,large⟩ := (g _ mv A ma).compact he
  have dis : Disjoint (K false) (K true) := by
    apply disjoint_left.mpr
    intro X a b
    exact Bool.false_ne_true ((sign false X a).mp ((sign true X b).mpr rfl))
  have cores := ((k false).transfer hm hw same).body_disjoint
    ((k true).transfer hm hw same) hw hc dis
  refine ⟨K,k,fun b => samples_compact e _,fun b s ms => (k b).mem_body ms,sign,
    disjoint_left.mpr (fun s a b => disjoint_left.mp cores a b),?_⟩
  have hi := ((body_compact (K false)).union (body_compact (K true))).measurableSet
  rw [measureReal_def,ν.map_apply' (sampleDigits_measurable e).aemeasurable hi] at large
  exact large

theorem sampleCode_injective (j : Index) : Function.Injective (sampleCode j) := by
  intro a b e
  apply (sampleHomeo j).injective
  exact funext fun i => Bool.eq_iff_iff.mpr (Set.ext_iff.mp e i)

/-- For an arbitrary class of samples it suffices that its trace
on the coded samples is a set of the model. -/
def classTrace (M : Set V) (j : Index) (C : Set Law.Sample) : Mixed.Family :=
  {X ∈ reals M | X ∈ sampleCode j '' C}

theorem TwoCores.regular {j : Index} {ν : ProbabilityMeasure Law.Sample}
    {C : Set Law.Sample} {ε : ℝ} (k : TwoCores M j ν (classTrace M j C) ε) :
    ∃ S T : Set Law.Sample, IsCompact S ∧ IsCompact T ∧ Disjoint S T ∧
      (∀ s ∈ S, sampleCode j s ∈ reals M → s ∈ C) ∧
      (∀ t ∈ T, sampleCode j t ∈ reals M → t ∉ C) ∧
      1 - ε < ν.val.real S + ν.val.real T := by
  obtain ⟨K,_,c,trace,sgn,dis,mass⟩ := k
  refine ⟨_,_,c true,c false,dis.symm,?_,?_,?_⟩
  · intro s hs ms
    have a := (sgn true _ ((trace true s ms).mp hs)).mpr rfl
    obtain ⟨u,hu,eq⟩ := a.2
    exact sampleCode_injective j eq ▸ hu
  · intro t ht mt h
    exact Bool.false_ne_true ((sgn false _ ((trace false t mt).mp ht)).mp
      ⟨mt,t,h,rfl⟩)
  · rw [measureReal_union dis (c true).measurableSet,add_comm] at mass
    exact mass

end Idempotent_Ultrafilters.Universe.Dyadic

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName Idempotent_Ultrafilters.Universe.Dyadic MeasureTheory

variable {M D : Set V} {K : V} {G : Set (P K)}

theorem inner_sample_regular (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := realInner ((site h e.height).ext G)
    ∀ j : Dyadic.Index, ∀ ν : ProbabilityMeasure Law.Sample,
      Dyadic.code (ν.map (sampleDigits j)) ∈ reals N →
      ∀ A, family A ∈ N → ∀ ε : ℝ, 0 < ε → TwoCores N j ν A ε := by
  intro N j ν mv A ma ε he
  have m := models e h hc hg
  exact GoodSampleLaw.cores (inner_law e h hm hc hg)
    m.lower m.outer m.choice m.reals_eq j ν mv A ma he

theorem over_reals_sample_regular (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G) :
    let N := RelativeL.overReals ((site h e.height).ext G)
    ∀ j : Dyadic.Index, ∀ ν : ProbabilityMeasure Law.Sample,
      Dyadic.code (ν.map (sampleDigits j)) ∈ reals N →
      ∀ A, family A ∈ N → ∀ ε : ℝ, 0 < ε → TwoCores N j ν A ε := by
  intro N j ν mv A ma ε he
  have m := models e h hc hg
  have n := RelativeL.least_reals m.outer
  exact GoodSampleLaw.cores (over_reals_law e h hm hc hg)
    n.zf m.outer m.choice n.same j ν mv A ma he

end Idempotent_Ultrafilters.Universe.Collapse
