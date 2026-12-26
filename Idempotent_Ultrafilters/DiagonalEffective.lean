module

public import Idempotent_Ultrafilters.DiagonalAlgorithm
public import Idempotent_Ultrafilters.CategoryDiagonal

/-! # Computable complementary branches through a cylinder array -/

@[expose] public section

namespace Idempotent_Ultrafilters

namespace Cantor.Diagonal

open Higher.Lambda.Henkin.Word

def zeros (p : ℕ) : Set ℕ := {i | bit p i = 0}

def cell (u : ℕ) := cylinder (zeros u) (length u)

theorem zeros_mem (u p : ℕ) : zeros p ∈ cell u ↔ test u p = 0 := by
  rw [test_iff]
  constructor
  · intro a i hi
    have b : bit p i = 0 ↔ bit u i = 0 := a i hi
    have c := bit_le p i
    have e := bit_le u i
    omega
  · intro a i hi
    exact (congrArg (· = 0) (a i hi).symm).to_iff

variable {o : ℕ → ℕ} (d : Covers o)

namespace Covers

theorem half_spec (i p : ℕ) :
    length p < length (d.half i p) ∧
    length (o (Nat.pair i (d.hit i p))) < length (d.half i p) ∧
    ∀ t < length (d.half i p), (t ∈ zeros (d.half i p) ↔ t ∉ zeros p) := by
  let u := o (Nat.pair i (d.hit i p))
  have l : length (d.half i p) = length p + (length u + 1) := by
    rw [half,flip_length]
    simp only [length,extend,word_code,List.length_append,List.length_map,List.length_range,u]
  refine ⟨by omega,by change length u < _; omega,?_⟩
  intro t a
  rw [half,flip_length] at a
  change bit (Higher.Lambda.Henkin.Word.flip 0 (extend p (length u))) t = 0 ↔ bit p t ≠ 0
  rw [flip_bit _ _ _ a,ite_eq_right (Nat.not_lt_zero _),Higher.PRCode.extend_read]
  have b := bit_le p t
  omega

theorem round_spec (i p : ℕ) :
    length p < length (d.round i p) ∧
    (∀ t < length (d.half i p), t ∈ zeros (d.round i p) ↔ t ∈ zeros p) ∧
    ∀ X ∈ cell (d.round i p), (∃ j, X ∈ cell (o (Nat.pair i j))) ∧
      (∃ j, Xᶜ ∈ cell (o (Nat.pair i j))) := by
  obtain ⟨a,b,c⟩ := d.half_spec i p
  obtain ⟨e,f,g⟩ := d.half_spec i (d.half i p)
  have old (t : ℕ) (l : t < length (d.half i p)) : t ∈ zeros (d.round i p) ↔ t ∈ zeros p :=
    (g t (lt_trans l e)).trans ((not_congr (c t l)).trans not_not)
  refine ⟨a.trans e,old,?_⟩
  intro X h
  constructor
  · refine ⟨d.hit i p,fun t l => ?_⟩
    have y := lt_trans l b
    exact (h t (lt_trans y e)).trans ((old t y).trans
      (((zeros_mem _ _).mpr (Nat.find_spec (d i p))) t l))
  · refine ⟨d.hit i (d.half i p),fun t l => ?_⟩
    have y := lt_trans l f
    exact (not_congr ((h t y).trans (g t y))).trans
      (not_not.trans (((zeros_mem _ _).mpr (Nat.find_spec (d i (d.half i p)))) t l))

theorem stages_step (i : ℕ) : d.stages (i+1) = d.round i (d.stages i) := rfl

private theorem branches_of_step (r : ℕ → ℕ) (hr : ∀ i, r (i+1) = d.round i (r i)) :
    ∀ i, (∃ j, {n | bit (r (n+1)) n = 0} ∈ cell (o (Nat.pair i j))) ∧
      (∃ j, {n | bit (r (n+1)) n = 0}ᶜ ∈ cell (o (Nat.pair i j))) := by
  let seq : ℕ → Prefix := fun i => (zeros (r i),length (r i))
  have spec (i : ℕ) := d.round_spec i (r i)
  have grow (i : ℕ) : (seq i).2 < (seq (i+1)).2 := by
    have e := spec i
    rw [← hr] at e
    exact e.1
  have ext (i : ℕ) : Extends (seq i) (seq (i+1)) := by
    refine ⟨(grow i).le,fun t l => ?_⟩
    have e := spec i
    rw [← hr] at e
    exact e.2.1 t
      (lt_trans l (d.half_spec i (r i)).1)
  intro i
  have e := spec i
  rw [← hr] at e
  exact e.2.2 {n | bit (r (n+1)) n = 0} (limit_cylinder seq ext grow (i+1))

theorem branches :
    ∀ i, (∃ j, {n | d.answer n = 0} ∈ cell (o (Nat.pair i j))) ∧
      (∃ j, {n | d.answer n = 0}ᶜ ∈ cell (o (Nat.pair i j))) :=
  d.branches_of_step d.stages d.stages_step

end Covers

theorem effective_branches (h : ∀ i p, ∃ j, zeros p ∈ cell (o (Nat.pair i j))) :
    ∃ f : ℕ → ℕ, ComputableIn {fun n => Part.some (o n)} f ∧
      (∀ n, f n ≤ 1) ∧ ∀ i, (∃ j, {n | f n = 0} ∈ cell (o (Nat.pair i j))) ∧
        (∃ j, {n | f n = 0}ᶜ ∈ cell (o (Nat.pair i j))) := by
  have a : Covers o := fun i p => (h i p).imp fun j e => (zeros_mem _ _).mp e
  exact ⟨a.answer,a.answer_total,fun _ => bit_le _ _,a.branches⟩

/-- Only cofinite membership and exclusion of complements on the tested
domain are used. In particular this works in a real domain closed under
computability relative to the array, without forming all subsets of ℕ. -/
theorem effective_disagreement (o : ℕ → ℕ) (U : Set (Set ℕ))
    (cof : ∀ X, (∃ k, ∀ n ≥ k, n ∈ X) → X ∈ U)
    (proper : ∀ X ∈ U, Xᶜ ∉ U) :
    ∃ f : ℕ → ℕ, ComputableIn {fun n => Part.some (o n)} f ∧ (∀ n, f n ≤ 1) ∧
      ¬ ({n | f n = 0} ∈ U ↔ ∀ i, ∃ j, {n | f n = 0} ∈ cell (o (Nat.pair i j))) := by
  by_contra! h
  have cover (i p : ℕ) : ∃ j, zeros p ∈ cell (o (Nat.pair i j)) := by
    have a : Total o (bit p) := Total.prim (bit_pr.comp (Primrec.const p) Primrec.id)
    apply (h (bit p) (Total.iff_computableIn.mp a) (bit_le p)).mp _ i
    refine cof _ ⟨length p,fun n hn => ?_⟩
    change bit p n = 0
    rw [bit,List.getI_eq_getElem?_getD,List.getElem?_eq_none hn]
    rfl
  obtain ⟨f,c,l,t⟩ := effective_branches cover
  have a := (h f c l).mpr fun i => (t i).1
  have b : Total o (fun n => 1 - f n) :=
    Total.binary Primrec.nat_sub (.prim (Primrec.const 1)) (Total.iff_computableIn.mpr c)
  have e : {n | 1 - f n = 0} = {n | f n = 0}ᶜ := by
    ext n
    change 1 - f n = 0 ↔ f n ≠ 0
    omega
  have v := h _ (Total.iff_computableIn.mp b) (fun _ => Nat.sub_le _ _)
  rw [e] at v
  exact proper _ a (v.mpr fun i => (t i).2)

end Cantor.Diagonal

end Idempotent_Ultrafilters
