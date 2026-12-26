module

public import Idempotent_Ultrafilters.MassVolume
public import Idempotent_Ultrafilters.UniverseGraphBy

/-! # Boolean operations on Cauchy streams of events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName
open scoped symmDiff

variable {M : Set V} {X C s t : V} {w : V → ℝ}

noncomputable def meet (s t : V) : V := omegaGraph fun i => readAt s i ∩ readAt t i
noncomputable def diff (s t : V) : V := omegaGraph fun i => readAt s i \ readAt t i
noncomputable def join (s t : V) : V := omegaGraph fun i => readAt s i ∪ readAt t i

@[simp] theorem readAt_meet (s t : V) (i : ℕ) :
    readAt (meet s t) i = readAt s i ∩ readAt t i := readAt_graph _ i

@[simp] theorem readAt_diff (s t : V) (i : ℕ) :
    readAt (diff s t) i = readAt s i \ readAt t i := readAt_graph _ i

@[simp] theorem readAt_join (s t : V) (i : ℕ) :
    readAt (join s t) i = readAt s i ∪ readAt t i := readAt_graph _ i

variable {k : ℕ} {a b : Env k → V}

theorem meet_term (h : TransitiveZF M) (ha : Term M a) (hb : Term M b) :
    Term M fun v => meet (a v) (b v) := by
  unfold meet
  apply Term.graph_by h
  have i := (first M k).num h
  exact (ha.weaken.readAt i h).intersection (hb.weaken.readAt i h) h

theorem diff_term (h : TransitiveZF M) (ha : Term M a) (hb : Term M b) :
    Term M fun v => diff (a v) (b v) := by
  unfold diff
  apply Term.graph_by h
  have i := (first M k).num h
  exact (ha.weaken.readAt i h).difference (hb.weaken.readAt i h) h

theorem join_term (h : TransitiveZF M) (ha : Term M a) (hb : Term M b) :
    Term M fun v => join (a v) (b v) := by
  unfold join
  apply Term.graph_by h
  have i := (first M k).num h
  exact (ha.weaken.readAt i h).join (hb.weaken.readAt i h) h

theorem Algebra.inter (alg : Algebra M X C) (A : V) (ha : A ∈ C) (B : V) (hb : B ∈ C) :
    A ∩ B ∈ C := by
  have eq : A ∩ B = A \ (A \ B) := by
    ext
    simp only [ZFSet.mem_inter,ZFSet.mem_sdiff]
    tauto
  rw [eq]
  exact alg.diff A ha _ (alg.diff A ha B hb)

/-- A binary set operation given by a truth function can change only
where one of its two inputs has changed. -/
theorem bool_subset {op : V → V → V} {P : Prop → Prop → Prop}
    (rule : ∀ A B z, z ∈ op A B ↔ P (z ∈ A) (z ∈ B)) (A B D E : V) :
    op A B ∆ op D E ⊆ (A ∆ D) ∪ (B ∆ E) := by
  intro z hz
  rw [mem_symm,rule,rule] at hz
  rw [ZFSet.mem_union,mem_symm,mem_symm]
  by_contra e
  have a : (z ∈ A) = (z ∈ D) := propext (by tauto)
  have b : (z ∈ B) = (z ∈ E) := propext (by tauto)
  rw [a,b] at hz
  tauto

theorem Stream.combine (hs : Stream C w s) (ht : Stream C w t)
    (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w)
    {op : V → V → V} {P : Prop → Prop → Prop}
    (closed : ∀ A ∈ C, ∀ B ∈ C, op A B ∈ C)
    (rule : ∀ A B z, z ∈ op A B ↔ P (z ∈ A) (z ∈ B)) :
    Stream C w (omegaGraph fun i => op (readAt s i) (readAt t i)) := by
  let f (i : ℕ) := op (readAt s i) (readAt t i)
  have fc (i : ℕ) : f i ∈ C := closed _ (hs.2.1 i) _ (ht.2.1 i)
  have fm (i : ℕ) : f i ∈ M := h.transitive alg.family (fc i)
  refine ⟨congrArg omegaGraph (funext fun i => (readAt_graph f i).symm),
    fun i => by simpa only [readAt_graph] using fc i,?_⟩
  intro r
  have pos : 0 < frac 1 r / 2 := by unfold frac; positivity
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt pos
  have half : frac 1 l < frac 1 r / 2 := by simpa only [frac,Nat.cast_one] using hl
  obtain ⟨m,hm⟩ := hs.2.2 l
  obtain ⟨n,hn⟩ := ht.2.2 l
  refine ⟨max m n,?_⟩
  intro i hi j hj
  rw [readAt_graph,readAt_graph]
  have si := hs.at_mem h alg
  have ti := ht.at_mem h alg
  have sa := internal_symm h (si i) (si j)
  have ta := internal_symm h (ti i) (ti j)
  have sub := bool_subset rule (readAt s i) (readAt t i) (readAt s j) (readAt t j)
  refine lt_of_le_of_lt (hw.mono h (internal_symm h (fm i) (fm j))
    (Reflection.union_mem h sa ta) sub) ?_
  apply lt_of_le_of_lt (hw.union_le h sa ta)
  have e := hm i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
  have d := hn i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  linarith

theorem Stream.meet (hs : Stream C w s) (ht : Stream C w t)
    (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w) :
    Stream C w (Mass.meet s t) :=
  hs.combine ht h alg hw (op := (· ∩ ·)) (P := And) alg.inter (fun _ _ _ => ZFSet.mem_inter)

theorem Stream.diff (hs : Stream C w s) (ht : Stream C w t)
    (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w) :
    Stream C w (Mass.diff s t) :=
  hs.combine ht h alg hw (op := (· \ ·)) (P := fun p q => p ∧ ¬ q)
    alg.diff (fun _ _ _ => ZFSet.mem_sdiff)

theorem Stream.join (hs : Stream C w s) (ht : Stream C w t)
    (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w) :
    Stream C w (Mass.join s t) :=
  hs.combine ht h alg hw (op := (· ∪ ·)) (P := Or) alg.join (fun _ _ _ => ZFSet.mem_union)

end Idempotent_Ultrafilters.Universe.Mass
