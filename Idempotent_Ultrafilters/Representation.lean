module

public import Idempotent_Ultrafilters.AnalyticCode
public import Idempotent_Ultrafilters.Front
public import Idempotent_Ultrafilters.FiniteTests

/-!
# Well-founded representation of analytic ultrafilter readouts

Call a support certified if its finite test cannot accept complementary
inputs simultaneously. Every large set contains such a support, since
otherwise taking limits would put complementary sets in an ultrafilter.
Minimal certified supports therefore constitute a front relative to the
large sets. The same front works for every input.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set

variable {p v : Ultrafilter ℕ} {Ξ : Bits × Witness → Bits}

def opp (a : Bits) : Bits := fun i => !(a i)

theorem supp_opp (a : Bits) : supp (opp a) = (supp a)ᶜ := by
  ext i
  simp [opp,supp]

namespace Tests

def Certified (Ξ : Bits × Witness → Bits) (s : Finset ℕ) : Prop :=
  ∀ a, Pass Ξ s a → ¬ Pass Ξ s (opp a)

theorem certified_hit (hp : Free p) (hc : Continuous Ξ)
    (hv : ∀ a, supp a ∈ v ↔ ∃ x, supp (Ξ (a,x)) ∈ p) (H : Set ℕ) (hH : H ∈ p) :
    ∃ s : Finset ℕ, Certified Ξ s ∧ (s : Set ℕ) ⊆ H := by
  by_contra hn
  have h (n : ℕ) : ∃ a, Pass Ξ (initial H n) a ∧ Pass Ξ (initial H n) (opp a) := by
    have hbad : ¬ Certified Ξ (initial H n) := fun h => hn ⟨_,h,initial_sub _ _⟩
    obtain ⟨a,ha⟩ := not_forall.mp hbad
    obtain ⟨h₁,h₂⟩ := not_imp.mp ha
    exact ⟨a,h₁,not_not.mp h₂⟩
  choose A hA hB using h
  obtain ⟨a,ha⟩ := bit_limit p A
  have hb (k : ℕ) : ∀ᶠ n in p, opp (A n) k = opp a k :=
    (ha k).mono fun _ e => congrArg Bool.not e
  have hpos := pass_limit hp hH hc hv ha hA
  have hneg := pass_limit hp hH hc hv (a := opp a) (A := fun n => opp (A n)) hb hB
  rw [supp_opp, Ultrafilter.compl_mem_iff_notMem] at hneg
  exact hneg hpos

/-- Discard all nonminimal stopping points. Minimality under inclusion
is stronger than minimality under end-extension. -/
def minimal (Ξ : Bits × Witness → Bits) : Set (Finset ℕ) :=
  {s | Certified Ξ s ∧ ∀ t : Finset ℕ, Certified Ξ t → t ⊆ s → s ⊆ t}

theorem minimal_front (hp : Free p) (hc : Continuous Ξ)
    (hv : ∀ a, supp a ∈ v ↔ ∃ x, supp (Ξ (a,x)) ∈ p) :
    Front p univ (minimal Ξ) := by
  refine ⟨univ_mem, fun _ _ => subset_univ _, ?_, ?_⟩
  · intro s hs a h hsa
    have hsub := hsa.2 s hs.1 Finset.subset_union_left
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      (lt_irrefl i) (h i (hsub (Finset.mem_union_right s hi)) i hi)
  · intro H hH _
    obtain ⟨s, hs, hsub⟩ := certified_hit hp hc hv H hH
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases hm : s ∈ minimal Ξ
      · exact ⟨s,hm,hsub⟩
      have hn : ¬ ∀ t : Finset ℕ, Certified Ξ t → t ⊆ s → s ⊆ t :=
        fun h => hm ⟨hs,h⟩
      obtain ⟨t,ht⟩ := not_forall.mp hn
      obtain ⟨ht',ht⟩ := not_imp.mp ht
      obtain ⟨hts,hst⟩ := not_imp.mp ht
      exact ih t ⟨hts,hst⟩ ht' (fun _ hi => hsub (hts hi))

end Tests

open Tests

/-- A continuous existential readout of an ultrafilter is computed by
a monotone tree of iterated limits over the selective ultrafilter. -/
theorem represented_continuous (hp : IsSelective p) (hc : Continuous Ξ)
    (hv : ∀ a, supp a ∈ v ↔ ∃ x, supp (Ξ (a,x)) ∈ p) : Represented p v := by
  have hF := minimal_front hp.1 hc hv
  obtain ⟨t, hm, ht⟩ := hF.tree hp (test Ξ) (fun s _ => test_cont Ξ s)
  have pos (a : Bits) (ha : supp a ∈ v) : t.eval p a := by
    obtain ⟨x,hx⟩ := (hv a).mp ha
    obtain ⟨H,hH,hh⟩ := pass_large hp hx
    exact ((ht a true).mpr
      ⟨H,hH,subset_univ _,fun s _ hs => test_iff.mpr (hh s hs)⟩).mpr rfl
  refine ⟨t, hm (fun s _ => test_mono Ξ s), fun a => ⟨?_,pos a⟩⟩
  intro h
  by_contra hn
  have h' := pos (opp a) (by rwa [supp_opp, Ultrafilter.compl_mem_iff_notMem])
  obtain ⟨H,hH,_,hh⟩ := (ht a true).mp (iff_of_true h rfl)
  obtain ⟨K,hK,_,hk⟩ := (ht (opp a) true).mp (iff_of_true h' rfl)
  obtain ⟨s,hs,hsub⟩ := hF.hit _ (inter_mem hH hK) (subset_univ _)
  exact hs.1 a (test_iff.mp (hh s hs (hsub.trans inter_subset_left)))
    (test_iff.mp (hk s hs (hsub.trans inter_subset_right)))

/-- Closed projection followed by existential quantification over large
sets, with no uniformization or genericity hypothesis. -/
theorem represented {Γ : Bits → Bits → Prop} (hp : IsSelective p) (h : Analytic Γ)
    (hv : ∀ a, supp a ∈ v ↔ ∃ y, supp y ∈ p ∧ Γ a y) : Represented p v := by
  obtain ⟨Ξ,hc,he⟩ := h.reduce hp.1
  exact represented_continuous hp hc (fun a => (hv a).trans (he a))

end Idempotent_Ultrafilters.Selective
