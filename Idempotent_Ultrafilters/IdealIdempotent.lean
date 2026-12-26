module

public import Idempotent_Ultrafilters.IdealRead
public import Idempotent_Ultrafilters.IdealDecide
public import Idempotent_Ultrafilters.IdealReturns
public import Idempotent_Ultrafilters.RawReduction

/-! # From an internal endpoint ideal back to an idempotent -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace EndpointIdeal

open Binary Set

variable {G : Set (Reservoir M)} {J : Mixed.Family} {A C : Set ℕ}

theorem trace_iff (hj : EndpointIdeal M J) (h : TransitiveZF M) (hg : Generic G)
    (ha : A ∈ reals M) (hc : C ∈ genericFamily G)
    (hd : ∀ s : ℕ, (high ⁻¹' C) \ blockSection A s ∈ J ∨
      (high ⁻¹' C) ∩ blockSection A s ∈ J) (s : ℕ) :
    s ∈ traceOf (idealRead M J G) A ↔ (high ⁻¹' C) \ blockSection A s ∈ J := by
  have hf := hj.read_free h hg
  have ht := (hj.read_low h hg (tail_mem_reals h (high s+1))).mpr ((hg.base h).tails _)
  constructor
  · intro hmem
    apply (hd s).resolve_right
    exact fun he => hj.read_disjoint h hg he (hf.inter
      ((hj.read_high h hg ((hg.base h).subset hc)).mpr hc) (hf.inter ht hmem))
  · intro he
    have hw : blockSection A s ∈ idealRead M J G := ⟨block_real h ha s,C,hc,he⟩
    exact hf.upward hw (shift_mem h ha s) fun _ ht' => ht'.2

theorem trace_internal (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (hd : DependentChoice M) (hg : Generic G) (ha : A ∈ reals M) :
    traceOf (idealRead M J G) A ∈ reals M := by
  obtain ⟨x,hx,e⟩ := hj.read_name h
  rw [← e G hg]
  exact readTrace_mem h hd hx hg ha

theorem trace_closed (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (hd : DependentChoice M) (hg : Generic G) (ha : A ∈ idealRead M J G) :
    traceOf (idealRead M J G) A ∈ idealRead M J G := by
  obtain ⟨ha',X,hx,hs⟩ := ha
  obtain ⟨Y,hy,hy'⟩ := hj.decide_sections h hd ha' hg
  have hf := hg.base h
  have hc := hf.inter hx hy
  have hm := hf.subset hc
  have ht := hj.trace_internal h hd hg ha'
  have hp : (high ⁻¹' (X ∩ Y)) \ A ∈ J :=
    hj.downward _ (diff_real h (preimage_real h (high_mem h) hm) ha') _ hs
      (fun _ ht' => ⟨ht'.1.1,ht'.2⟩)
  have d (s : ℕ) := hj.decide_mono h (block_real h ha' s) (hf.subset hy) hm
    (finite_empty.subset (fun _ hu => (hu.2 hu.1.2).elim)) (hy' s)
  exact ⟨ht,_,hc,hj.returns h ha' hm hp d ht (hj.trace_iff h hg ha' hc d)⟩

theorem read_idem (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (hd : DependentChoice M) (hg : Generic G) :
    Mixed.IdempotentOn (reals M) (idealRead M J G) := by
  intro D hd'
  have hf := hj.read_free h hg
  refine ⟨hj.trace_closed h hd hg,fun e => (hf.either _ hd').resolve_right ?_⟩
  intro he
  obtain ⟨n,hn,hn'⟩ := free_disjoint hf e (hj.trace_closed h hd hg he)
  exact (hf.compl_iff (shift_mem h hd' n)).mpr hn hn'

theorem realizes (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (hd : DependentChoice M) (hg : Generic G) :
    HasIdempotent ((reservoirSite h).ext G) := by
  obtain ⟨x,hx,he⟩ := hj.read_value h
  unfold HasIdempotent
  rw [← (hg.adjoins h hd).same]
  exact ⟨_,((reservoirSite h).mem_ext G _).mpr ⟨x,hx,he G hg⟩,hj.read_free h hg,
    hj.read_idem h hd hg⟩

end EndpointIdeal

end Idempotent_Ultrafilters.Universe
