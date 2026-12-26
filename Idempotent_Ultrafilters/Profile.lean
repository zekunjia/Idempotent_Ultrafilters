module

public import Idempotent_Ultrafilters.Words
public import Idempotent_Ultrafilters.Prefix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Countable profiles and simultaneous realization

A profile prescribes one bit per term. Its equation reads the prescribed
bits of the immediate subterms, using zero for a missing child. A single
infinite support can realize two profiles exactly when all finite lists
of equations have infinitely many simultaneous solutions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open Set

abbrev Sample := (Words.Word → Bool) × (ℕ → Bool)
abbrev Tests := ℕ → Sample → ℕ → Bool

def Realizes (F : Tests) (s : Sample) (Y : Set ℕ) : Prop :=
  Y.Infinite ∧ ∀ i, ∃ k, ∀ m ∈ Y, k ≤ m → F i s m = s.2 i

/-- The first component of the argument of a test consists of the mask
and a sequence of child answers. The last component is the test point. -/
inductive Term where
  | node (test : Sample × ℕ → Bool) (borel : Measurable test) (next : ℕ → Option Term)

def Term.test : Term → Sample × ℕ → Bool
  | .node f _ _ => f

def Term.child : Term → ℕ → Option Term
  | .node _ _ t => t

theorem Term.measurable_test (t : Term) : Measurable t.test := by
  cases t with
  | node _ h _ => exact h

/-- An enumeration without repetitions, closed under immediate subterms.
A lookup names the actual child, not an arbitrary dependency. -/
structure Catalog where
  term : ℕ → Term
  inj : Function.Injective term
  index : ℕ → ℕ → Option ℕ
  child : ∀ i n, (term i).child n = (index i n).map term

theorem catalog_of_closed {t : ℕ → Term} (hi : Function.Injective t)
    (h : ∀ i n u, (t i).child n = some u → ∃ j, t j = u) :
    ∃ C : Catalog, C.term = t := by
  have step (i n : ℕ) : ∃ j : Option ℕ, (t i).child n = j.map t := by
    cases he : (t i).child n with
    | none => exact ⟨none,rfl⟩
    | some u =>
      obtain ⟨j,rfl⟩ := h i n u he
      exact ⟨some j,rfl⟩
  choose index he using step
  exact ⟨⟨t,hi,index,he⟩,rfl⟩

def Catalog.answers (C : Catalog) (i : ℕ) (s : Sample) : ℕ → Bool :=
  fun n => ((C.index i n).map s.2).getD false

def Catalog.tests (C : Catalog) : Tests := fun i s m =>
  (C.term i).test ((s.1,C.answers i s),m)

theorem Catalog.measurable_answers (C : Catalog) (i : ℕ) : Measurable (C.answers i) := by
  refine measurable_pi_iff.mpr fun n => ?_
  unfold answers
  cases C.index i n with
  | none => exact measurable_const
  | some j => exact (measurable_pi_apply j).comp measurable_snd

theorem Catalog.measurable_tests (C : Catalog) (i m : ℕ) :
    Measurable (fun s => C.tests i s m) :=
  (C.term i).measurable_test.comp
    ((measurable_fst.prodMk (C.measurable_answers i)).prodMk measurable_const)

private theorem measurable_infinite {α : Type} [MeasurableSpace α] {X : α → Set ℕ}
    (h : ∀ m, Measurable (fun x => m ∈ X x)) :
    Measurable (fun x => (X x).Infinite) := by
  have eq : (fun x => (X x).Infinite) = fun x => ∀ n : ℕ, ∃ m ∈ X x, n < m := by
    funext x
    apply propext
    refine ⟨fun hx => hx.exists_gt,fun he hf => ?_⟩
    obtain ⟨n,hn⟩ := hf.bddAbove
    obtain ⟨m,hm,hlt⟩ := he n
    exact hlt.not_ge (hn hm)
  rw [eq]
  exact Measurable.forall fun n => Measurable.exists fun m => (h m).and measurable_const

/-- Realization is Borel as a relation of the sample and the support. -/
theorem measurable_realizes {F : Tests} (hf : ∀ i m, Measurable (fun s => F i s m)) :
    MeasurableSet {z : Sample × (ℕ → Bool) | Realizes F z.1 (support z.2)} := by
  have hm (m : ℕ) : Measurable (fun z : Sample × (ℕ → Bool) => m ∈ support z.2) := by
    change Measurable (fun z : Sample × (ℕ → Bool) => z.2 m = true)
    have h₁ : Measurable (fun z : Sample × (ℕ → Bool) => z.2 m) :=
      (measurable_pi_apply m).comp measurable_snd
    exact h₁.eq_const true
  have he (i m : ℕ) : Measurable (fun z : Sample × (ℕ → Bool) => F i z.1 m = z.1.2 i) :=
    ((hf i m).comp measurable_fst).eq
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  apply measurableSet_setOfPred.mpr
  unfold Realizes
  refine (measurable_infinite (X := fun z : Sample × (ℕ → Bool) => support z.2) hm).and ?_
  exact Measurable.forall fun i => Measurable.exists fun k => Measurable.forall fun m =>
    (hm m).imp (measurable_const.imp (he i m))

theorem Catalog.measurable_realizes (C : Catalog) :
    MeasurableSet {z : Sample × (ℕ → Bool) | Realizes C.tests z.1 (support z.2)} :=
  Law.measurable_realizes C.measurable_tests

/-- Every finite collection of simultaneous requirements holds infinitely
often. Allowing the same index set on both sides loses no generality. -/
def JointFinite (F : Tests) (X : Set ℕ) (s t : Sample) : Prop :=
  ∀ L : Finset ℕ, {m ∈ X | ∀ i ∈ L, F i s m = s.2 i ∧ F i t m = t.2 i}.Infinite

variable {F : Tests} {s t : Sample} {X Y : Set ℕ}

theorem Realizes.restrict (h : Realizes F s Y) (hX : X.Infinite) (hs : X ⊆ Y) :
    Realizes F s X := by
  refine ⟨hX, fun i => ?_⟩
  obtain ⟨k,hk⟩ := h.2 i
  exact ⟨k,fun m hm => hk m (hs hm)⟩

theorem simultaneous_iff :
    (∃ Y ⊆ X, Realizes F s Y ∧ Realizes F t Y) ↔ JointFinite F X s t := by
  constructor
  · rintro ⟨Y,hY,hs,ht⟩ L
    choose a ha using hs.2
    choose b hb using ht.2
    let k := L.sup (fun i => max (a i) (b i))
    apply (hs.1.sdiff (finite_Iio k)).mono
    intro m hm
    have hkm : k ≤ m := le_of_not_gt hm.2
    refine ⟨hY hm.1,fun i hi => ?_⟩
    have h : max (a i) (b i) ≤ m := (Finset.le_sup (f := fun j => max (a j) (b j)) hi).trans hkm
    exact ⟨ha i m hm.1 (le_trans (le_max_left _ _) h),hb i m hm.1 (le_trans (le_max_right _ _) h)⟩
  · intro h
    choose f hf hgt using fun n => (h (Finset.range n)).exists_gt n
    have hi : (range f).Infinite := by
      intro hfin
      obtain ⟨k,hk⟩ := hfin.bddAbove
      exact (hgt k).not_ge (hk (mem_range_self k))
    have both (i : ℕ) : ∃ k, ∀ m ∈ range f, k ≤ m →
        F i s m = s.2 i ∧ F i t m = t.2 i := by
      obtain ⟨k,hk⟩ := ((finite_Iic i).image f).bddAbove
      refine ⟨k+1,?_⟩
      rintro _ ⟨n,rfl⟩ hkn
      have hlt : i < n := lt_of_not_ge fun hni =>
        (Nat.not_succ_le_self k) (hkn.trans (hk ⟨n,hni,rfl⟩))
      exact (hf n).2 i (Finset.mem_range.mpr hlt)
    choose k hk using both
    exact ⟨range f,range_subset_iff.mpr (fun n => (hf n).1),
      ⟨hi,fun i => ⟨k i,fun m hm hkm => (hk i m hm hkm).1⟩⟩,
      ⟨hi,fun i => ⟨k i,fun m hm hkm => (hk i m hm hkm).2⟩⟩⟩

theorem realizer_iff :
    (∃ Y ⊆ X, Realizes F s Y) ↔
      ∀ L : Finset ℕ, {m ∈ X | ∀ i ∈ L, F i s m = s.2 i}.Infinite := by
  simpa only [JointFinite, and_self] using
    (simultaneous_iff (X := X) (s := s) (t := s) (F := F))

/-- The finite criterion keeps the projection onto one or two samples Borel. -/
theorem measurable_joint {F : Tests} (hf : ∀ i m, Measurable (fun s => F i s m))
    (X : Set ℕ) : MeasurableSet {z : Sample × Sample | JointFinite F X z.1 z.2} := by
  have he (i m : ℕ) : Measurable (fun s : Sample => F i s m = s.2 i) :=
    (hf i m).eq ((measurable_pi_apply i).comp measurable_snd)
  apply measurableSet_setOfPred.mpr
  unfold JointFinite
  refine Measurable.forall fun L => measurable_infinite ?_
  intro m
  simp only [mem_ofPred_eq]
  exact measurable_const.and (Measurable.forall fun i => measurable_const.imp
    (((he i m).comp measurable_fst).and ((he i m).comp measurable_snd)))

theorem measurable_simultaneous {F : Tests} (hf : ∀ i m, Measurable (fun s => F i s m))
    (X : Set ℕ) : MeasurableSet {z : Sample × Sample |
      ∃ Y ⊆ X, Realizes F z.1 Y ∧ Realizes F z.2 Y} := by
  simp only [simultaneous_iff]
  exact measurable_joint hf X

theorem measurable_exists_realizer {F : Tests} (hf : ∀ i m, Measurable (fun s => F i s m))
    (X : Set ℕ) : MeasurableSet {s : Sample | ∃ Y ⊆ X, Realizes F s Y} := by
  have hd : Measurable (fun x : Sample => (x,x)) := measurable_id.prodMk measurable_id
  simpa only [preimage_ofPred_eq, and_self] using (measurable_simultaneous hf X).preimage hd

end Idempotent_Ultrafilters.Law
