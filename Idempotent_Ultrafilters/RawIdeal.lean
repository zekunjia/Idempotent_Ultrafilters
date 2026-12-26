module

public import Idempotent_Ultrafilters.RawNull
public import Idempotent_Ultrafilters.UniverseAlgebra
public import Idempotent_Ultrafilters.UniverseEndpoints
public import Idempotent_Ultrafilters.UniverseBinary

/-! # An internal ideal from a uniform name with prescribed projections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set Binary

/-- Section at a nonzero numerical code. The gap in binary support
ensures that the addition in the test is carry-free. -/
def blockSection (A : Set ℕ) (s : ℕ) := {t | high s < low t ∧ t + s ∈ A}

structure EndpointIdeal (M : Set V) (J : Mixed.Family) : Prop where
  internal : family J ∈ M
  subset : J ⊆ reals M
  empty : ∅ ∈ J
  proper : univ ∉ J
  downward : ∀ A ∈ reals M, ∀ B ∈ J, A ⊆ B → A ∈ J
  union : ∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J
  finite : ∀ C ∈ reals M, high ⁻¹' C ∈ J ↔ C.Finite
  agree : ∀ C ∈ reals M, symmDiff (high ⁻¹' C) (low ⁻¹' C) ∈ J
  basis : ∀ A ∈ reals M, A ∉ J → ∃ C ∈ reals M, C.Infinite ∧ (high ⁻¹' C) \ A ∈ J
  step : ∀ A ∈ reals M, A ∉ J → ∃ s ∈ A, 0 < s ∧
    A ∩ blockSection A s ∈ reals M ∧ A ∩ blockSection A s ∉ J

noncomputable def readFamily (h : TransitiveZF M) (x : V) (G : Set (Reservoir M)) :
    Mixed.Family := {A | real A ∈ (reservoirSite h).value G x}

structure EndpointName (h : TransitiveZF M) (x : V) : Prop where
  inside : x ∈ M
  free : ∀ G, Generic G → Mixed.FreeOn (reals M) (readFamily h x G)
  idem : ∀ G, Generic G → Mixed.IdempotentOn (reals M) (readFamily h x G)
  first : ∀ G, Generic G → ∀ A ∈ reals M, low ⁻¹' A ∈ readFamily h x G ↔ A ∈ genericFamily G
  last : ∀ G, Generic G → ∀ A ∈ reals M, high ⁻¹' A ∈ readFamily h x G ↔ A ∈ genericFamily G

namespace EndpointName

variable {h : TransitiveZF M} {x : V}

theorem positive_section (e : EndpointName h x) (hm : M.Countable)
    {A : Set ℕ} (ha : A ∈ reals M) (hp : A ∉ nullFamily h x) :
    ∃ s ∈ A, 0 < s ∧ A ∩ blockSection A s ∈ reals M ∧
      A ∩ blockSection A s ∉ nullFamily h x := by
  obtain ⟨p,hp'⟩ := positive_condition h hm e.inside ha hp
  obtain ⟨G,hg,hpg⟩ := exists_generic hm p
  have hf := e.free G hg
  have hw : A ∈ readFamily h x G := hp' G hg hpg
  have ht := ((e.idem G hg) A ha).mp hw
  have tail (n : ℕ) := (e.first G hg _ (tail_mem_reals h n)).mpr ((hg.base h).tails n)
  obtain ⟨s,⟨hs,hr⟩,pos⟩ := free_disjoint hf (hf.inter hw ht) (tail 1)
  have hs0 : 0 < s := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    change 1 ≤ low s at pos
    simp [hz,low] at pos
  have hmem : A ∩ blockSection A s ∈ readFamily h x G :=
    hf.inter hw (hf.inter (tail (high s+1)) hr)
  exact ⟨s,hs,hs0,hf.subset hmem,fun hn => hn.2 G hg hmem⟩

theorem basis (e : EndpointName h x) (hm : M.Countable)
    {A : Set ℕ} (ha : A ∈ reals M) (hp : A ∉ nullFamily h x) :
    ∃ C ∈ reals M, C.Infinite ∧ (high ⁻¹' C) \ A ∈ nullFamily h x := by
  obtain ⟨p,hp'⟩ := positive_condition h hm e.inside ha hp
  have hr := preimage_real h (high_mem h) p.mem
  refine ⟨p.val,p.mem,p.inf,diff_real h hr ha,?_⟩
  intro G hg hn
  have hf := e.free G hg
  have hx := hf.upward hn hr (show (high ⁻¹' p.val) \ A ⊆ high ⁻¹' p.val from sdiff_subset)
  obtain ⟨q,hq,he⟩ := (e.last G hg _ p.mem).mp hx
  have eq : q = p := by cases p; cases q; congr
  obtain ⟨z,hz,hz'⟩ := free_disjoint hf hn (hp' G hg (eq ▸ hq))
  exact hz.2 hz'

theorem finite_iff (e : EndpointName h x) (hm : M.Countable)
    {C : Set ℕ} (hc : C ∈ reals M) : high ⁻¹' C ∈ nullFamily h x ↔ C.Finite := by
  constructor
  · intro hn
    by_contra hi
    let p : Reservoir M := ⟨C,hc,hi⟩
    obtain ⟨G,hg,hp⟩ := exists_generic hm p
    exact hn.2 G hg ((e.last G hg _ hc).mpr ⟨p,hp,rfl⟩)
  · intro hf
    refine ⟨preimage_real h (high_mem h) hc,?_⟩
    intro G hg ha
    obtain ⟨p,_,rfl⟩ := (e.last G hg _ hc).mp ha
    exact p.inf hf

theorem agreement (e : EndpointName h x) {C : Set ℕ} (hc : C ∈ reals M) :
    symmDiff (high ⁻¹' C) (low ⁻¹' C) ∈ nullFamily h x := by
  have hu := preimage_real h (high_mem h) hc
  have hv := preimage_real h (low_mem h) hc
  refine ⟨symm_real h hu hv,?_⟩
  intro G hg hn
  have hf := e.free G hg
  have eq := (e.last G hg _ hc).trans (e.first G hg _ hc).symm
  rw [Set.symmDiff_def] at hn
  rcases free_union hf (diff_real h hu hv) (diff_real h hv hu) hn with h₁|h₂
  · obtain ⟨_,hz,hz'⟩ := free_disjoint hf h₁ (eq.mp (hf.upward h₁ hu sdiff_subset))
    exact hz.2 hz'
  · obtain ⟨_,hz,hz'⟩ := free_disjoint hf h₂ (eq.mpr (hf.upward h₂ hv sdiff_subset))
    exact hz.2 hz'

theorem ideal (e : EndpointName h x) (hm : M.Countable) : EndpointIdeal M (nullFamily h x) := by
  refine ⟨null_mem h hm e.inside,fun _ ha => ha.1,
    ⟨empty_real h,fun G hg => (e.free G hg).empty⟩,?_,?_,?_,
    fun _ hc => e.finite_iff hm hc,fun _ hc => e.agreement hc,
    fun _ ha => e.basis hm ha,fun _ ha => e.positive_section hm ha⟩
  · intro hn
    let p : Reservoir M := ⟨univ,univ_real h,infinite_univ⟩
    obtain ⟨G,hg,_⟩ := exists_generic hm p
    exact hn.2 G hg (e.free G hg).univ
  · exact fun _ ha _ hb hab => ⟨ha,fun G hg hx => hb.2 G hg
      ((e.free G hg).upward hx hb.1 hab)⟩
  · intro A ha B hb
    exact ⟨union_real h ha.1 hb.1,fun G hg hu =>
      (free_union (e.free G hg) ha.1 hb.1 hu).elim (ha.2 G hg) (hb.2 G hg)⟩

end EndpointName

end Idempotent_Ultrafilters.Universe
