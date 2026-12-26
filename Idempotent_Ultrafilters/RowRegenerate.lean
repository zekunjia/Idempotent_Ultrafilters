module

public import Idempotent_Ultrafilters.MinimalTree
public import Idempotent_Ultrafilters.Regeneration

/-!
# Recovering a row from local agreement

Separate the two ultrafilters by a set E. The first input acts on E,
the second on its complement. Local agreement forces the required pair
of bounds by moving to a nearby point below or above the prescribed input.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set
open scoped Classical

variable {p r v : UF}

private theorem bounds {F : Test} (hm : ∀ {x y : Mask}, x ⊆ y → F x → F y)
    (hr : Regular v F) (he : ∀ x, Local v F x → (F x ↔ x ∈ r))
    {E : Mask} (hE : E ∈ r) (hD : Eᶜ ∈ v) (a z : Mask) :
    (a ∈ r → z ∈ v → F (fill Eᶜ a z)) ∧ (a ∉ r → z ∉ v → ¬ F (fill Eᶜ a z)) := by
  let u := fill Eᶜ a z
  constructor
  · intro ha hz
    obtain ⟨y,hy,hlocal⟩ := hr _ (inter_mem hD hz) u
    have hym : y ∈ r := by
      refine mem_of_superset (inter_mem ha hE) fun i hi => ?_
      exact (hy i (fun h => h.1 hi.2)).mp (.inl ⟨hi.1,fun h => h hi.2⟩)
    have hs : y ⊆ u := by
      intro i hi
      by_cases h : i ∈ Eᶜ ∩ z
      · exact .inr ⟨h.2,h.1⟩
      · exact (hy i h).mpr hi
    exact hm hs ((he y hlocal).mpr hym)
  · intro ha hz hu
    obtain ⟨y,hy,hlocal⟩ := hr _ (inter_mem hD (Ultrafilter.compl_mem_iff_notMem.mpr hz)) u
    have hs : u ⊆ y := by
      intro i hi
      apply (hy i ?_).mp hi
      exact fun h => hi.elim (fun h' => h'.2 h.1) (fun h' => h.2 h'.1)
    have hym := (he y hlocal).mp (hm hs hu)
    refine ha (mem_of_superset (inter_mem hym hE) fun i hi => ?_)
    have h := (hy i (fun h => h.1 hi.2)).mpr hi.1
    exact h.elim And.left (fun h' => (h'.2 hi.2).elim)

private noncomputable def route (D : Mask) (x : ℕ ⊕ ℕ → Bool) : Bits :=
  fun n => x (if n ∈ D then .inr n else .inl n)

private theorem routed (D : Mask) (a z : Bits) :
    supp (route D (Sum.elim a z)) = fill D (supp a) (supp z) := by
  ext i
  by_cases h : i ∈ D <;> simp [route,supp,fill,h]

private theorem fill_twice (B w D a x : Mask) :
    fill B w (fill D a x) = fill (B ∩ D) (fill B w a) x := by
  ext i
  simp only [fill,mem_union,Set.mem_sdiff,mem_inter_iff]
  tauto

/-- A proper row agreeing locally with an ultrafilter different from the
limit represents that ultrafilter by a monotone tree. -/
theorem row_represented (hp : IsSelective p) (t : Tree ℕ) (ht : t.Mono)
    (hn : ∀ D : Mask, D ∈ v → ∀ w : Mask, ¬ ∀ x : Mask,
      t.eval p (bits (fill D w x)) ↔ x ∈ v)
    (B w : Mask) (hb : B ∈ v) (hne : r ≠ v)
    (hr : Regular v (fun x => t.eval p (bits (fill B w x))))
    (he : ∀ x, Local v (fun x => t.eval p (bits (fill B w x))) x →
      (t.eval p (bits (fill B w x)) ↔ x ∈ r)) : Represented p r := by
  obtain ⟨E,hE,hD⟩ := separate hne
  let F := fun x => t.eval p (bits (fill B w x))
  have hm {x y : Mask} (hxy : x ⊆ y) : F x → F y := by
    apply ht.eval
    rw [← fillBits_bits, ← fillBits_bits]
    apply monotone_fillBits
    intro i
    rw [Bool.le_iff_imp, bits_true, bits_true]
    exact fun hi => hxy hi
  have hbound := bounds hm hr he hE hD
  let f := fillBits B w ∘ route Eᶜ
  have hc : Continuous f :=
    (continuous_fillBits B w).comp (continuous_pi fun i => continuous_apply _)
  let u := t.pull f hc
  have hu (a z : Bits) : u.eval p (Sum.elim a z) ↔ F (fill Eᶜ (supp a) (supp z)) := by
    rw [show u = t.pull f hc from rfl, t.eval_pull]
    simp only [f,Function.comp_apply,fillBits,routed,F]
  refine regenerate (v := v) hp u ?_ ?_ ?_
  · exact fun a z ha hz => (hu a z).mpr ((hbound _ _).1 ha hz)
  · exact fun a z ha hz h => (hbound _ _).2 ha hz ((hu a z).mp h)
  · intro a h
    apply hn _ (inter_mem hb hD) (fill B w (supp a))
    intro x
    have hx := (hu a (bits x)).symm.trans (h (bits x))
    rw [show supp (bits x) = x from support_bits x] at hx
    rw [← fill_twice]
    exact hx

end Idempotent_Ultrafilters.Selective
