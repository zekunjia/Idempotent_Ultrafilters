module

public import Idempotent_Ultrafilters.RawUniform

/-! # Transferring finite-fiber recovery to a prescribed endpoint -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set Binary

abbrev MapCode (M : Set V) (a : ℕ → ℕ) := omegaGraph (fun i => nat (a i)) ∈ M

def Projection (M : Set V) (U W : Mixed.Family) (a : ℕ → ℕ) : Prop :=
  ∀ C ∈ reals M, a ⁻¹' C ∈ U ↔ C ∈ W

variable {U : Mixed.Family} {G : Set (Reservoir M)} {a b d f k t : ℕ → ℕ}

theorem image_push (h : TransitiveZF M) (hf : MapCode M f) (hi : Function.Injective f)
    (hg : Generic G) {C : Set ℕ} (hc : C ∈ reals M) :
    f '' C ∈ genericFamily (pushed f G) ↔ C ∈ genericFamily G := by
  rw [mem_push h hf hi hg (image_real h hf hc),Set.preimage_image_eq _ hi]

theorem ranged (h : TransitiveZF M) (hf : MapCode M f) : Set.range f ∈ reals M := by
  simpa only [Set.image_univ] using image_real h hf (univ_real h)

theorem pushed_contains (h : TransitiveZF M) (hg : Generic G)
    {p : Reservoir M} (hs : Set.range f ⊆ p.val) : p ∈ pushed f G := by
  change f ⁻¹' p.val ∈ genericFamily G
  have e : f ⁻¹' p.val = univ := eq_univ_of_forall fun i => hs (mem_range_self i)
  rw [e]
  exact (hg.free h).univ

theorem positive_numbers (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U) :
    {n | 1 ≤ n} ∈ U := by
  refine (hu.either _ (tail_mem_reals h 1)).resolve_right ?_
  intro he
  apply hu.free 0
  have eq : {n : ℕ | 1 ≤ n}ᶜ = {0} := by ext; simp
  rwa [eq] at he

theorem align (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (hg : Generic G) (hf : MapCode M f) (hi : Function.Injective f)
    (ha : MapCode M a) (hb : MapCode M b) (hd : MapCode M d) (ht : MapCode M t)
    (he : ∀ n i, b n = f i → k n = i) (hs : ∀ n, n ≠ 0 → d (t n) = k (a n))
    (hr : Projection M U (genericFamily (pushed f G)) (b ∘ a)) :
    Projection M U (genericFamily G) (d ∘ t) := by
  have hz := ranged h hf
  have hy := (hr _ hz).mpr ((mem_push h hf hi hg hz).mpr (by
    have e : f ⁻¹' Set.range f = univ := eq_univ_of_forall mem_range_self
    rw [e]
    exact (hg.free h).univ))
  have hbase := hu.inter (positive_numbers h hu) hy
  intro C hc
  rw [← image_push h hf hi hg hc,← hr _ (image_real h hf hc)]
  have equiv (n) (hn : 1 ≤ n) (hn' : b (a n) ∈ Set.range f) :
      d (t n) ∈ C ↔ b (a n) ∈ f '' C := by
    obtain ⟨i,hj⟩ := hn'
    rw [hs n (Nat.ne_of_gt hn),he _ _ hj.symm,← hj]
    exact (hi.mem_set_image).symm
  constructor
  · intro e
    exact hu.upward (hu.inter hbase e) (preimage_real h ha (preimage_real h hb (image_real h hf hc)))
      (fun n z => (equiv n z.1.1 z.1.2).mp z.2)
  · intro e
    exact hu.upward (hu.inter hbase e) (preimage_real h ht (preimage_real h hd hc))
      (fun n z => (equiv n z.1.1 z.1.2).mpr z.2)

end Idempotent_Ultrafilters.Universe
