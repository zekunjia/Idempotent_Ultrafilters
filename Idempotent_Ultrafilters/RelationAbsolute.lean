module

public import Idempotent_Ultrafilters.UniverseOrderAbsolute

/-!
# Absoluteness of well-founded relations

Internal minimality rules out loops and forces the existence of descending
membership certificates at every point. The certificates then witness
well-foundedness on arbitrary external subsets. Neither linearity nor
transitivity of the relation, nor choice in the universe, is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {A R : V}

/-- Certificates previously used for strict predecessor pairs can be built
using minimality alone, with no comparability assumption. -/
theorem ranked_of_minimal (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M)
    (hi : ∀ B ∈ M, B ⊆ A → (∃ x, x ∈ B) → ∃ x ∈ B, ∀ y ∈ B, ZFSet.pair y x ∉ R)
    {a : V} (hx : a ∈ A) : IndexOrder.Ranked M A R a := by
  by_contra hn
  obtain ⟨D,hd,he⟩ := (IndexOrder.ranked_def h ha hr (first M 0)).neg.separate h ha
  obtain ⟨x,hx',hmin⟩ := hi D hd (fun _ hd' => ((he _).mp hd').1)
    ⟨a,(he a).mpr ⟨hx,hn⟩⟩
  obtain ⟨hxa,hbad⟩ := (he x).mp hx'
  apply hbad
  apply IndexOrder.ranked_step h ha hr hxa
  intro y hy hyx
  by_contra hfail
  exact hmin y ((he y).mpr ⟨hy,hfail⟩) hyx.1

theorem external_minimal (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M)
    (hi : ∀ B ∈ M, B ⊆ A → (∃ x, x ∈ B) → ∃ x ∈ B, ∀ y ∈ B, ZFSet.pair y x ∉ R)
    (C : Set V) (sub : ∀ x ∈ C, x ∈ A) (hc : C.Nonempty) :
    ∃ x ∈ C, ∀ y ∈ C, ZFSet.pair y x ∉ R := by
  have irrefl (x : V) (hx : x ∈ A) : ZFSet.pair x x ∉ R := by
    have hm := h.transitive ha hx
    have hs : ({x} : V) ⊆ A := by
      intro y hy
      obtain rfl := ZFSet.mem_singleton.mp hy
      exact hx
    have he : x ∈ ({x} : V) := ZFSet.mem_singleton.mpr rfl
    obtain ⟨y,hy,hmin⟩ := hi _ (insert_mem h hm h.empty) hs ⟨x,he⟩
    obtain rfl := ZFSet.mem_singleton.mp hy
    exact hmin _ he
  obtain ⟨a,hac⟩ := hc
  obtain ⟨D,_,cert,z,hz,he⟩ := ranked_of_minimal h ha hr hi (sub a hac)
  by_contra hbad
  have impossible (t : V) (ht : t ∈ M) : ∀ x ∈ C, ZFSet.pair x t ∈ D → False := by
    induction t using ZFSet.inductionOn with
    | h t ih =>
      intro x hx hxt
      have fail : ¬∀ y ∈ C, ZFSet.pair y x ∉ R := fun e => hbad ⟨x,hx,e⟩
      push Not at fail
      obtain ⟨y,hy,hyx⟩ := fail
      have ne : y ≠ x := by
        intro e
        subst y
        exact irrefl x (sub x hx) hyx
      obtain ⟨v,hv,he'⟩ := cert x (sub x hx) t ht hxt y (sub y hy) ⟨hyx,ne⟩
      exact ih v hv (h.transitive ht hv) y hy he'
  exact impossible z hz a hac he

end Idempotent_Ultrafilters.Universe
