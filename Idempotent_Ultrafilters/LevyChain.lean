module

public import Idempotent_Ultrafilters.Antichain
public import Idempotent_Ultrafilters.Levy

/-! # The chain condition and bounded support for collapse names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Levy

open Cardinal Set
open scoped Classical

variable {κ : Type} [LinearOrder κ]

noncomputable def pairs (p : Cond κ) : Finset ((κ × ℕ) × κ) :=
  p.finite.toFinset.image (fun e => ((e.1,e.2.1),e.2.2))

theorem mem_pairs {p : Cond κ} {i : κ × ℕ} {a : κ} :
    (i,a) ∈ pairs p ↔ (i.1,i.2,a) ∈ p.graph := by
  simp only [pairs,Finset.mem_image,Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨_,_,_⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h
  · exact fun h => ⟨_,h,rfl⟩

def Antichain (A : Set (Cond κ)) := A.Pairwise fun p q => ¬ Compatible p q

theorem chain_condition (hc : (#κ).IsRegular) (hu : ℵ₀ < #κ)
    (hs : ∀ ξ : κ, #(Iio ξ) < #κ) {A : Set (Cond κ)} (ha : Antichain A) :
    #A < #κ := by
  refine Assignments.chain_condition (graph := pairs) (B := fun i => Iio i.1)
    hc hu (fun i => hs i.1) (fun p _ _ h => p.bound (mem_pairs.mp h))
    (fun p _ _ _ h h' => p.single (mem_pairs.mp h) (mem_pairs.mp h')) ?_
  intro p hp q hq hn
  by_contra! h
  exact ha hp hq hn (compatible_iff.mpr fun ξ n a b e d =>
    h (ξ,n) a b (mem_pairs.mpr e) (mem_pairs.mpr d))

theorem small_bounded [NoMaxOrder κ] (hc : (#κ).IsRegular)
    (hs : ∀ ξ : κ, #(Iio ξ) < #κ) {A : Set κ} (ha : #A < #κ) :
    ∃ β, ∀ ξ ∈ A, ξ < β := by
  by_contra! h
  have e : (⋃ a : A, Iio a.val) = Set.univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y,hy⟩ := exists_gt x
    obtain ⟨a,ha',hle⟩ := h y
    exact mem_iUnion.mpr ⟨⟨a,ha'⟩,hy.trans_le hle⟩
  have lt : #(⋃ a : A, Iio a.val) < #κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hc ha).mpr fun a => hs a.val
  rw [e,mk_univ] at lt
  exact lt_irrefl _ lt

/-- A countable sequence of antichains is supported on a single
proper initial segment. No inaccessibility beyond regularity is used. -/
theorem bounded_antichains [NoMaxOrder κ] [Nonempty κ]
    (hc : (#κ).IsRegular) (hu : ℵ₀ < #κ)
    (hs : ∀ ξ : κ, #(Iio ξ) < #κ) (A : ℕ → Set (Cond κ))
    (ha : ∀ n, Antichain (A n)) : ∃ β, ∀ n, ∀ p ∈ A n, Below β p := by
  let B := ⋃ n, A n
  have hb : #B < #κ := (card_iUnion_lt_iff_forall_of_isRegular hc
    (mk_nat.trans_lt hu)).mpr fun n => chain_condition hc hu hs (ha n)
  choose f hf using fun p : B => bounded p.val
  obtain ⟨β,hβ⟩ := small_bounded hc hs (mk_range_le (f := f) |>.trans_lt hb)
  refine ⟨β,fun n p hp => ?_⟩
  let q : B := ⟨p,mem_iUnion.mpr ⟨n,hp⟩⟩
  exact fun _ _ _ he => (hf q he).trans (hβ _ (mem_range_self q))
