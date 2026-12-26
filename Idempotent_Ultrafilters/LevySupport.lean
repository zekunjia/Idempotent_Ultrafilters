module

public import Idempotent_Ultrafilters.LevyChain
public import Mathlib.Order.Zorn

/-! # Nice names and bounded reading of reals in the Lévy collapse -/

@[expose] public section

namespace Idempotent_Ultrafilters.Levy

open Set Cardinal
open scoped Classical

variable {κ : Type} [LinearOrder κ]

def cone (D : Set (Cond κ)) := {p | ∃ q ∈ D, p ≤ q}

theorem antichain_cover (D : Set (Cond κ)) :
    ∃ A ⊆ cone D, Antichain A ∧ ∀ p ∈ cone D, ∃ q ∈ A, Compatible p q := by
  let S := {A | A ⊆ cone D ∧ Antichain A}
  have closed (T : Set (Set (Cond κ))) (ht : T ⊆ S)
      (hh : IsChain (· ⊆ ·) T) : ∃ B ∈ S, ∀ a ∈ T, a ⊆ B := by
    refine ⟨⋃₀ T,⟨sUnion_subset fun _ h => (ht h).1,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    intro p hp q hq hn
    obtain ⟨u,hu,hu'⟩ := mem_sUnion.mp hp
    obtain ⟨v,hv,hv'⟩ := mem_sUnion.mp hq
    obtain ⟨w,hw,huw,hvw⟩ := hh.directedOn u hu v hv
    exact (ht hw).2 (huw hu') (hvw hv') hn
  obtain ⟨A,⟨ha,he⟩,hm⟩ := zorn_subset S closed
  refine ⟨A,ha,he,fun p hp => ?_⟩
  by_contra! h
  have hi : Antichain (insert p A) := by
    apply Set.Pairwise.insert he
    intro q hq _
    exact ⟨h q hq,fun ⟨r,hr,k⟩ => h q hq ⟨r,k,hr⟩⟩
  have e := hm (y := insert p A) ⟨insert_subset hp ha,hi⟩ (subset_insert p A)
  exact h p (e (mem_insert _ _)) ⟨p,le_rfl,le_rfl⟩

def value (D : ℕ → Set (Cond κ)) (G : Set (Cond κ)) : Set ℕ :=
  {n | Meets G (D n)}

def properFilter (G : Set (Cond κ)) :=
  DirectedOn (· ≥ ·) G ∧ ∀ p ∈ G, ∀ q, p ≤ q → q ∈ G

def decides (A D : Set (Cond κ)) :=
  {p | p ∈ cone A ∨ ∀ q ∈ D, ¬ Compatible p q}

theorem decides_dense {A D : Set (Cond κ)}
    (h : ∀ p ∈ cone D, ∃ q ∈ A, Compatible p q) : Dense (decides A D) := by
  intro p
  by_cases hn : ∀ q ∈ D, ¬ Compatible p q
  · exact ⟨p,Or.inr hn,le_rfl⟩
  push Not at hn
  obtain ⟨q,hq,r,hr,hr'⟩ := hn
  obtain ⟨a,ha,t,ht,ht'⟩ := h r ⟨q,hq,hr'⟩
  exact ⟨t,Or.inl ⟨a,ha,ht'⟩,ht.trans hr⟩

/-- One proper initial segment suffices for a name given by arbitrary
sets of positive conditions, on every filter meeting the indicated
countable family of dense decision sets. -/
theorem real_support [NoMaxOrder κ] [Nonempty κ]
    (hc : (#κ).IsRegular) (hu : ℵ₀ < #κ) (hs : ∀ ξ : κ, #(Iio ξ) < #κ)
    (D : ℕ → Set (Cond κ)) :
    ∃ (β : κ) (A : ℕ → Set (Cond κ)), (∀ n, Antichain (A n)) ∧
      (∀ n, ∀ p ∈ A n, Below β p) ∧ (∀ n, Dense (decides (A n) (D n))) ∧
      ∀ G, properFilter G → (∀ n, Meets G (decides (A n) (D n))) →
        value D G = value A (lower β '' G) := by
  choose A hA ha hd using fun n => antichain_cover (D n)
  obtain ⟨β,hβ⟩ := bounded_antichains hc hu hs A ha
  refine ⟨β,A,ha,hβ,fun n => decides_dense (hd n),fun G hg hmeet => ?_⟩
  ext n
  constructor
  · rintro ⟨q,hq,hq'⟩
    obtain ⟨p,hp,hdec⟩ := hmeet n
    obtain ⟨r,_,hr,hr'⟩ := hg.1 p hp q hq
    obtain ⟨a,ha,hle⟩ := Or.resolve_right hdec (fun h => h q hq' ⟨r,hr,hr'⟩)
    exact ⟨a,⟨a,hg.2 p hp a hle,(hβ n a ha).eq_lower⟩,ha⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,hn⟩
    obtain ⟨q,hq,hle⟩ := hA n hn
    exact ⟨q,hg.2 p hp q ((le_lower p β).trans hle),hq⟩

end Idempotent_Ultrafilters.Levy
