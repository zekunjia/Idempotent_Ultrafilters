module

public import Idempotent_Ultrafilters.ObserveTable
public import Mathlib.Basic.Denumerable

/-! # Reading a child-closed sequence with repeated entries -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Orbit

open Set Words

def singletonWord (n : ℕ) : Word := ⟨{n},Finset.singleton_nonempty _⟩

theorem singletonWord_inj : Function.Injective singletonWord := by
  intro i j h
  simpa [singletonWord] using congrArg Subtype.val h

/-- A countably infinite supply of distinct, childless tests. -/
def probe (i : ℕ) : Term := .node (fun z => z.1.1 (singletonWord (z.2 + i)))
  (by
    apply measurable_to_bool
    have e : (fun z : Sample × ℕ => z.1.1 (singletonWord (z.2 + i))) ⁻¹' {true} =
        ⋃ n : ℕ, {z : Sample × ℕ | z.2 = n} ∩
          {z : Sample × ℕ | z.1.1 (singletonWord (n+i)) = true} := by
      ext z
      simp
    rw [e]
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter
      (measurable_snd (measurableSet_singleton n)) ?_
    have hm : Measurable (fun z : Sample × ℕ => z.1.1 (singletonWord (n+i))) :=
      (measurable_pi_apply _).comp measurable_fst.fst
    exact hm (measurableSet_singleton true))
  (fun _ => none)

theorem probe_inj : Function.Injective probe := by
  intro i j h
  let s : Sample := (fun w => decide (w = singletonWord i),fun _ => false)
  have he := congrArg (fun t : Term => t.test (s,0)) h
  simpa [s,probe,Term.test,singletonWord_inj.eq_iff,eq_comm] using he

def probes : Catalog := ⟨probe,probe_inj,fun _ _ => none,fun _ _ => rfl⟩

/-- A listing need not be injective, and may have finite range. The auxiliary
catalog has no repetitions; only its indicated slots will be consulted. -/
structure Listing where
  base : Catalog
  slot : ℕ → ℕ
  index : ℕ → ℕ → Option ℕ
  child : ∀ i n, base.index (slot i) n = (index i n).map slot

namespace Listing

def term (L : Listing) (i : ℕ) := L.base.term (L.slot i)

def ofCatalog (C : Catalog) : Listing :=
  ⟨C,id,C.index,by intro i n; simp⟩

instance : Coe Catalog Listing := ⟨ofCatalog⟩

theorem of_closed {t : ℕ → Term}
    (h : ∀ i n u, (t i).child n = some u → ∃ j, t j = u) :
    ∃ L : Listing, L.term = t := by
  let T := range t ∪ range probe
  have ht : T.Countable := (countable_range _).union (countable_range _)
  have hi : T.Infinite := (infinite_range_of_injective probe_inj).mono subset_union_right
  let _ := ht.to_subtype
  let _ := hi.to_subtype
  let _ := Encodable.ofCountable T
  let _ := Denumerable.ofEncodableOfInfinite T
  let f := (Denumerable.eqv T).symm
  let t' := fun i => (f i).val
  let slot := fun i => f.symm ⟨t i,Or.inl (mem_range_self i)⟩
  have eq (i : ℕ) : t' (slot i) = t i := by simp [slot,t']
  have hi' : Function.Injective t' := Subtype.val_injective.comp f.injective
  have cl (i n u) (e : (t' i).child n = some u) : ∃ j, t' j = u := by
    have ht' : t' i ∈ T := (f i).property
    rcases ht' with ⟨k,hk⟩|⟨k,hk⟩
    · rw [← hk] at e
      obtain ⟨j,hj⟩ := h k n u e
      exact ⟨slot j,(eq _).trans hj⟩
    · rw [← hk] at e
      contradiction
  obtain ⟨C,hC⟩ := catalog_of_closed hi' cl
  have ce (i) : C.term (slot i) = t i := hC ▸ eq i
  have ix (i n) : ∃ j : Option ℕ, C.index (slot i) n = j.map slot := by
    cases e : C.index (slot i) n with
    | none => exact ⟨none,rfl⟩
    | some u =>
      have a := C.child (slot i) n
      rw [ce,e] at a
      obtain ⟨j,hj⟩ := h i n _ a
      exact ⟨some j,congrArg some (C.inj ((ce j).trans hj)).symm⟩
  choose I hI using ix
  exact ⟨⟨C,slot,I,hI⟩,funext ce⟩

def observe (L : Listing) (x : TablePoint) : Sample :=
  ((L.base.observe x).1,(L.base.observe x).2 ∘ L.slot)

theorem measurable_observe (L : Listing) : Measurable L.observe :=
  L.base.measurable_observe.fst.prodMk
    (measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (L.slot i)).comp L.base.measurable_observe.snd)

def answers (L : Listing) (i : ℕ) (s : Sample) (k : ℕ) : Bool :=
  ((L.index i k).map s.2).getD false

def tests (L : Listing) : Tests :=
  fun i s m => (L.term i).test ((s.1,L.answers i s),m)

theorem measurable_tests (L : Listing) (i m : ℕ) :
    Measurable fun s => L.tests i s m := by
  have a : Measurable (L.answers i) := by
    apply measurable_pi_iff.mpr
    intro k
    unfold answers
    cases L.index i k with
    | none => exact measurable_const
    | some n => exact (measurable_pi_apply n).comp measurable_snd
  exact (L.term i).measurable_test.comp
    ((measurable_fst.prodMk a).prodMk measurable_const)

theorem equation_observe (L : Listing) (a : Shift) (x : TablePoint) (n i : ℕ)
    (h : x ∈ tableTest (a,L.term i) n) :
    L.tests i (L.observe (tableAction a x)) n = (L.observe (tableAction a x)).2 i := by
  have e (y : TablePoint) :
      L.answers i (L.observe y) = L.base.answers (L.slot i) (L.base.observe y) := by
    funext k
    simp [answers,Catalog.answers,L.child,observe]
  unfold tests
  rw [e]
  exact L.base.equation_observe a x n (L.slot i) h

end Listing

end Idempotent_Ultrafilters.Law.Orbit
