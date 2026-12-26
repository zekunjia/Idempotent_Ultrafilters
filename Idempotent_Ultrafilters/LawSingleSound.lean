module

public import Idempotent_Ultrafilters.LawSingleColumn
public import Idempotent_Ultrafilters.LawSingleIntermediate
public import Idempotent_Ultrafilters.TransferExtraWeave

/-! # Sound readings of coded samples

The positive finite-word codes start at one. The first track of a
sample uses all indices starting at zero; shifting by one reconciles
the two conventions without assuming that the shift fixes the mask.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set Words Collapse Law.Orbit MeasureTheory

set_option synthInstance.maxSize 512

theorem shifted_mask (U : Set V) (h : TransitiveZF U) (A : Set ℕ) (ha : A ∈ reals U) :
    ∃ B ∈ reals U, Arrays.mask B = numbers.toEmbedding ⁻¹' A := by
  let B := {i : ℕ | ∃ j ∈ A, j+1 = i}
  have mb : B ∈ reals U := by
    have r : Definable U fun v : Env 1 => ∃ j ∈ A, j + 1 = num (v 0) := by
      apply exNat h
      have j := (first U 1).num h
      exact ((j.mem (Term.param (mem_reals.mp ha))).congr (fun _ _ => mem_real)).and
        (((j.succ h).eq ((first U 0).num h).lift).congr (fun _ _ => nat_inj.eq_iff))
    exact (realAbstraction h (fun _ : Env 0 => fun i => i ∈ B) r).closed Fin.elim0
      (fun k => Fin.elim0 k)
  refine ⟨B,mb,Set.ext fun w => ?_⟩
  change (∃ j ∈ A, j + 1 = encode w) ↔ encode w - 1 ∈ A
  have pos := lo_lt_encode w
  constructor
  · rintro ⟨j,hj,e⟩
    rwa [← e,Nat.add_sub_cancel]
  exact fun e => ⟨_,e,by omega⟩

theorem realized_of_pseudo {T : Law.Tests} {z : Law.Sample} {Y : Set ℕ}
    {U : Set V} (cov : range (Law.testSet T z) = reals U)
    (f : Mixed.FreeOn (reals U) (answerFamily T z))
    (bit : ∀ i, Law.testSet T z i ∈ answerFamily T z ↔ z.2 i = true)
    (p : Pseudo (answerFamily T z) Y) :
    Law.Realizes T z Y := by
  refine ⟨p.1,fun i => ?_⟩
  have bad : {m ∈ Y | T i z m ≠ z.2 i}.Finite := by
    by_cases e : z.2 i = true
    · exact (p.2 _ ((bit i).mpr e)).subset fun _ a => ⟨a.1,fun b => a.2 (Eq.trans b e.symm)⟩
    have ma := cov.subset (mem_range_self i)
    have opp := (f.either _ ma).resolve_left ((bit i).not.mpr e)
    apply (p.2 _ opp).subset
    intro m t
    refine ⟨t.1,fun no => ?_⟩
    exact t.2 (Bool.eq_iff_iff.mpr (iff_of_false no e))
  obtain ⟨b,hb⟩ := bad.bddAbove
  exact ⟨b+1,fun m my bm => by_contra fun ne => (Nat.not_lt.mpr (hb ⟨my,ne⟩)) bm⟩

variable {M D N : Set V} {v : Mixed.Family} {R X : Set ℕ}
  {K : V} {G : Set (P K)} {C : Listing}

variable (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
  (hg : (site h e.height).GroundGeneric G) (m : Intermediate e h G N)

include hc hg m

theorem System.Single.coded {c : Word ↪ ℕ}
    {d : System N ((site h e.height).ext G) v R} {s : ℕ → Member d.B}
    {T : Law.Tests} {z : Law.Sample} (a : d.Single s c T X z) (f : d.Complete s)
    (ms : omegaGraph (fun i => (s i).val) ∈ (site h e.height).ext G)
    (mp : {i | T i z 0 = true} ∈ reals ((site h e.height).ext G))
    (ec : ∀ U, TransitiveZF U → ∀ A ∈ reals U, ∃ A' ∈ reals U, Arrays.mask A' = c ⁻¹' A) :
    let W := (site h e.height).ext G
    (∃ Y ∈ reals W, Law.Realizes T z Y) ∧
      ∃ U, Intermediate e h G U ∧ N ⊆ U ∧
        (∃ A ∈ reals U, Arrays.mask A = support z.1) ∧
        family (answerFamily T z) ∈ U ∧
        Mixed.FreeOn (reals U) (answerFamily T z) ∧
        ∀ Y, Law.Realizes T z Y → Pseudo (answerFamily T z) Y := by
  intro W
  obtain ⟨U,iu,sub,⟨Z,mz,eq⟩,cov,mu,free,all⟩ := a.intermediate e h hc hg m f ms mp
  obtain ⟨T,mt,t⟩ := ec U iu.zf Z mz
  refine ⟨?_,U,iu,sub,⟨T,mt,t.trans eq⟩,mu,free,all⟩
  obtain ⟨a',ma',below⟩ := iu.below
  obtain ⟨Y,my,py⟩ := pseudo_below e h hc hg ma' iu.zf below _ mu free
  obtain ⟨_,_,_,_,_,_,_,_,bit,_⟩ := a
  exact ⟨Y,my,realized_of_pseudo cov free bit py⟩

namespace Circuit.Presentation

variable (L : Presentation N ((site h e.height).ext G) numbers.toEmbedding C)
  (d : System N ((site h e.height).ext G) v R)

theorem coded_single {z : Law.Sample}
    (cert : d.Single (L.labels d) numbers.toEmbedding C.tests X z)
    (f : d.Complete (L.labels d))
    (mz : Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals ((site h e.height).ext G)) :
    let W := (site h e.height).ext G
    (∃ Y ∈ reals W, Law.Realizes C.tests z Y) ∧
      ∃ U, Intermediate e h G U ∧ N ⊆ U ∧
        (∃ A ∈ reals U, Arrays.mask A = support z.1) ∧
        family (answerFamily C.tests z) ∈ U ∧
        Mixed.FreeOn (reals U) (answerFamily C.tests z) ∧
        ∀ Y, Law.Realizes C.tests z Y → Pseudo (answerFamily C.tests z) Y := by
  intro W
  have hw := (site h e.height).generic_extension h hg
  obtain ⟨a,b⟩ := Dyadic.sample_parts hw mz
  have coord : numbers.toEmbedding ⁻¹' {i | z.1 (numbers.symm i) = true} = support z.1 := by
    ext t
    change z.1 (numbers.symm (numbers t)) = true ↔ z.1 t = true
    rw [Equiv.symm_apply_apply]
  have col := L.column_mem d hw (m.sub hg) a coord b (L.respects_of_single d cert) 0
  exact cert.coded e h hc hg m f (L.labels_mem d hw (m.sub hg)) col shifted_mask

/-- A single Borel conull set works for every coded sample; the common
comparison parameter belongs already to the earlier model. -/
theorem sound (hm : M.Countable) (hx : X ∈ v) (f : d.Complete (L.labels d))
    {F : Words.Family} {r : Set ℕ} (mr : r ∈ reals N)
    (compare : ∀ B, Intermediate e h G B → r ∈ reals B →
      ∀ A ∈ reals B, ∀ w, family w ∈ B → Mixed.FreeOn (reals B) w →
        ∃! b : Bool, ∀ Y ∈ reals ((site h e.height).ext G),
          Pseudo w Y → SoundOn F (Arrays.mask A) b Y) :
    let W := (site h e.height).ext G
    ∃ U : Set Law.Sample, MeasurableSet U ∧ (L.marginal d).toMeasure U = 1 ∧
      ∀ z ∈ U, Dyadic.sampleCode (Dyadic.weave numbers) z ∈ reals W →
        (∃ Y ∈ reals W, Law.Realizes C.tests z Y) ∧
        ∃ b : Bool, ∀ Y ∈ reals W, Law.Realizes C.tests z Y → SoundOn F (support z.1) b Y := by
  intro W
  obtain ⟨U,mu,eu,all⟩ := L.single (m.countable hm) hx f
  refine ⟨U,mu,eu,fun z uz mz => ?_⟩
  obtain ⟨realizer,B,inter,sub,⟨A,ma,eq⟩,mw,fw,pseudo⟩ :=
    coded_single e h hc hg m L d (all z uz) f mz
  obtain ⟨b,ok,_⟩ := compare B inter (sub (mem_reals.mp mr)) A ma _ mw fw
  rw [eq] at ok
  exact ⟨realizer,b,fun Y my hy => ok Y my (pseudo Y hy)⟩

end Circuit.Presentation

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
