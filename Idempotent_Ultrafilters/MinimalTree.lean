module

public import Idempotent_Ultrafilters.TreeCube
public import Idempotent_Ultrafilters.SelectivePlay
public import Idempotent_Ultrafilters.Prefix

/-!
# Finding a representation with no exact child restriction

Descend into any child that still computes the ultrafilter after fixing
coordinates off a large set. Accumulate the substitutions on the input:
the descent is structural on the original well-founded tree.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter

noncomputable def fillBits (D w : Mask) (x : Bits) : Bits := bits (fill D w (supp x))

theorem fillBits_bits (D w x : Mask) : fillBits D w (bits x) = bits (fill D w x) := by
  change bits (fill D w (support (bits x))) = _
  rw [support_bits]

theorem continuous_fillBits (D w : Mask) : Continuous (fillBits D w) := by
  apply Reads.continuous (F := fill D w)
  intro n
  refine ⟨n+1, fun x y h => ?_⟩
  simp only [fill, mem_union, mem_inter_iff, h n (Nat.lt_succ_self n)]

theorem monotone_fillBits (D w : Mask) : Monotone (fillBits D w) := by
  intro x y h i
  rw [Bool.le_iff_imp, fillBits, fillBits, bits_true, bits_true]
  exact fun ha => ha.imp_right (fun hs => ⟨Bool.le_iff_imp.mp (h i) hs.1, hs.2⟩)

variable {p v : UF}

private theorem descend (hv : Free v) (t : Tree ℕ) (ht : t.Mono)
    (F : Bits → Bits) (hc : Continuous F) (hm : Monotone F)
    (he : ∀ x : Mask, t.eval p (F (bits x)) ↔ x ∈ v) :
    ∃ u : ℕ → Tree ℕ, (∀ i, (u i).Mono) ∧
      (∀ A : Mask, A ∈ v ↔ {i | (u i).eval p (bits A)} ∈ p) ∧
      ∀ i (D : Mask), D ∈ v → ∀ w : Mask, ¬ ∀ x : Mask,
        (u i).eval p (bits (fill D w x)) ↔ x ∈ v := by
  induction t generalizing F with
  | leaf g hg =>
    obtain ⟨k,hk⟩ := continuous_bit_bound (hg.comp hc)
    let A := {n : ℕ | k ≤ n}
    have h : g (F (bits A)) = g (F (bits ∅)) := by
      refine hk _ _ fun i hi => Bool.eq_iff_iff.mpr ?_
      simp [A, Nat.not_le_of_gt hi]
    have hA : g (F (bits A)) = true := (he A).mpr (hv.tail k)
    exact (empty_notMem (v : Filter ℕ) ((he ∅).mp (h.symm.trans hA))).elim
  | node t ih =>
    let u : ℕ → Tree ℕ := fun i => (t i).pull F hc
    have hu (i) : (u i).Mono := Tree.Mono.pull (ht i) hc hm
    have ha (A : Mask) : A ∈ v ↔ {i | (u i).eval p (bits A)} ∈ p := by
      simp only [u, Tree.eval_pull]
      exact (he A).symm
    by_cases h : ∃ (i : ℕ) (D : Mask), D ∈ v ∧ ∃ w : Mask, ∀ x : Mask,
        (u i).eval p (bits (fill D w x)) ↔ x ∈ v
    · obtain ⟨i,D,_,w,hw⟩ := h
      refine ih i (ht i) (F ∘ fillBits D w) (hc.comp (continuous_fillBits D w))
        (hm.comp (monotone_fillBits D w)) ?_
      intro x
      rw [Function.comp_apply, fillBits_bits]
      exact ((t i).eval_pull p F hc _).symm.trans (hw x)
    · exact ⟨u,hu,ha,fun i D hD w hw => h ⟨i,D,hD,w,hw⟩⟩

/-- Minimality here is the exact local non-representability property,
not a choice of ordinal notation for the ranks. -/
theorem exists_minimal (hr : Represented p v) (hv : Free v) :
    ∃ t : ℕ → Tree ℕ, (∀ i, (t i).Mono) ∧
      (∀ A : Mask, A ∈ v ↔ {i | (t i).eval p (bits A)} ∈ p) ∧
      ∀ i (D : Mask), D ∈ v → ∀ w : Mask, ¬ ∀ x : Mask,
        (t i).eval p (bits (fill D w x)) ↔ x ∈ v := by
  obtain ⟨t,ht,he⟩ := hr
  refine descend hv t ht id continuous_id monotone_id (fun x => (he (bits x)).trans ?_)
  change support (bits x) ∈ v ↔ _
  rw [support_bits]

end Idempotent_Ultrafilters.Selective
