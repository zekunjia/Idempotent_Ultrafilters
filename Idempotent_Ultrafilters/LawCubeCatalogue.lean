module

public import Idempotent_Ultrafilters.ProjectiveCoords
public import Idempotent_Ultrafilters.Profile
public import Idempotent_Ultrafilters.InitialLaw

/-!
# The binary coordinate system for Borel tests on well-founded terms

All masks share the same basic random bits. Every indexed term adds one
answer per group element. Only the positions of the immediate children
can be read when computing a test. Missing children contribute false.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace Idempotent_Ultrafilters.Law.Cube

structure Catalogue (I G : Type*) [LinearOrder I] [AddCommGroup G] where
  mask : G → Words.Word → Bool
  mask_zero : ∀ w, mask 0 w = false
  mask_add : ∀ a b w, mask (a+b) w = (mask a w ^^ mask b w)
  exp : ∀ a : G, a + a = 0
  term : I → Term
  index : I → ℕ → Option I
  child : ∀ i n, (term i).child n = (index i n).map term
  earlier : ∀ i n j, index i n = some j → j < i

namespace Catalogue

abbrev Coord (I G : Type*) := Words.Word ⊕ G × I

variable {I G : Type*} [LinearOrder I] [AddCommGroup G] (C : Catalogue I G)

def Admissible (A : Set (Coord I G)) : Prop :=
  (∀ w, Sum.inl w ∈ A) ∧
  (∀ g i, Sum.inr (g,i) ∈ A → ∀ a, Sum.inr (g+a,i) ∈ A) ∧
  (∀ g i, Sum.inr (g,i) ∈ A → ∀ n j, C.index i n = some j → Sum.inr (g,j) ∈ A)

theorem admissible {s : Set I} (h : IsLowerSet s) : C.Admissible (coords Words.Word G s) :=
  ⟨fun _ => trivial,fun _ _ he _ => he,fun _ i he n j e => h (C.earlier i n j e).le he⟩

variable {A B : Set (Coord I G)}

open scoped Classical in
noncomputable def read (x : A → Bool) (k : Coord I G) : Bool :=
  if h : k ∈ A then x ⟨k,h⟩ else false

omit [LinearOrder I] [AddCommGroup G] in
theorem read_mem (x : A → Bool) (k : Coord I G) (hk : k ∈ A) :
    read x k = x ⟨k,hk⟩ := by simp [read,hk]

omit [LinearOrder I] [AddCommGroup G] in
theorem read_cut (h : A ⊆ B) (x : B → Bool) (k : Coord I G) (hk : k ∈ A) :
    read (cut (inclusion h) x) k = read x k := by
  rw [read_mem _ _ hk, read_mem _ _ (h hk)]
  rfl

omit [LinearOrder I] [AddCommGroup G] in
theorem read_measurable (A : Set (Coord I G)) (k : Coord I G) :
    Measurable (fun x : A → Bool => read x k) := by
  by_cases h : k ∈ A
  · simp only [read, dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [read, dite_eq_right h]
    exact measurable_const

omit [LinearOrder I] [AddCommGroup G] in
theorem read_continuous (A : Set (Coord I G)) (k : Coord I G) :
    Continuous (fun x : A → Bool => read x k) := by
  by_cases h : k ∈ A
  · simp only [read, dite_eq_left h]
    exact continuous_apply _
  · simp only [read, dite_eq_right h]
    exact continuous_const

noncomputable def shifted (g : G) (x : A → Bool) (w : Words.Word) : Bool :=
  read x (.inl w) ^^ C.mask g w

noncomputable def answers (g : G) (i : I) (x : A → Bool) (n : ℕ) : Bool :=
  ((C.index i n).map fun j => read x (.inr (g,j))).getD false

noncomputable def value (A : Set (Coord I G)) (i : I) (g : G) (n : ℕ) (x : A → Bool) : Bool :=
  (C.term i).test ((C.shifted g x,C.answers g i x),n)

noncomputable def test (A : Set (Coord I G)) (e : G × I) (n : ℕ) : Set (A → Bool) :=
  {x | C.value A e.2 e.1 n x = read x (.inr e)}

noncomputable def translate (A : Set (Coord I G)) (a : G) (x : A → Bool) (k : A) : Bool :=
  Sum.elim (C.shifted a x) (fun e => read x (.inr (e.1+a,e.2))) k.val

theorem shifted_measurable (A : Set (Coord I G)) (g : G) :
    Measurable (fun x : A → Bool => C.shifted g x) := by
  apply Measurable.of_eval
  intro w
  exact (measurable_of_countable (fun b : Bool => b ^^ C.mask g w)).comp
    (read_measurable A (.inl w))

theorem answers_measurable (A : Set (Coord I G)) (g : G) (i : I) :
    Measurable (fun x : A → Bool => C.answers g i x) := by
  apply Measurable.of_eval
  intro n
  unfold answers
  cases C.index i n with
  | none => exact measurable_const
  | some j => exact read_measurable A (.inr (g,j))

theorem value_measurable (A : Set (Coord I G)) (i : I) (g : G) (n : ℕ) :
    Measurable (C.value A i g n) :=
  (C.term i).measurable_test.comp
    (((C.shifted_measurable A g).prodMk (C.answers_measurable A g i)).prodMk measurable_const)

theorem test_measurable (A : Set (Coord I G)) (e : G × I) (n : ℕ) :
    MeasurableSet (C.test A e n) :=
  measurableSet_eq_fun (C.value_measurable A e.2 e.1 n) (read_measurable A (.inr e))

theorem translate_measurable (A : Set (Coord I G)) (a : G) : Measurable (C.translate A a) := by
  apply Measurable.of_eval
  rintro ⟨w|e,_⟩
  · exact (measurable_pi_apply w).comp (C.shifted_measurable A a)
  · exact read_measurable A (.inr (e.1+a,e.2))

theorem translate_continuous (A : Set (Coord I G)) (a : G) : Continuous (C.translate A a) := by
  apply continuous_pi
  rintro ⟨w|e,_⟩
  · exact (continuous_of_discreteTopology (f := fun b : Bool => b ^^ C.mask a w)).comp
      (read_continuous A (.inl w))
  · exact read_continuous A (.inr (e.1+a,e.2))

theorem shifted_cut (ha : C.Admissible A) (h : A ⊆ B) (x : B → Bool) (g : G) :
    C.shifted g (cut (inclusion h) x) = C.shifted g x := by
  funext w
  unfold shifted
  rw [read_cut _ _ _ (ha.1 w)]

theorem value_cut (ha : C.Admissible A) (h : A ⊆ B) (x : B → Bool) (g : G) (i : I)
    (hc : ∀ n j, C.index i n = some j → Sum.inr (g,j) ∈ A) (n : ℕ) :
    C.value A i g n (cut (inclusion h) x) = C.value B i g n x := by
  have e : C.answers g i (cut (inclusion h) x) = C.answers g i x := by
    funext m
    unfold answers
    cases he : C.index i m with
    | none => rfl
    | some j => exact read_cut h x _ (hc m j he)
  unfold value
  rw [C.shifted_cut ha h x, e]

theorem translate_cut (ha : C.Admissible A) (h : A ⊆ B) (a : G) (x : B → Bool) :
    cut (inclusion h) (C.translate B a x) = C.translate A a (cut (inclusion h) x) := by
  funext k
  rcases k with ⟨w|⟨g,i⟩,hk⟩
  · exact congrFun (C.shifted_cut ha h x a).symm w
  · exact (read_cut h x _ (ha.2.1 g i hk a)).symm

theorem factors (ha : C.Admissible A) (h : A ⊆ B) (e : G × I)
    (he : Sum.inr e ∈ A) (n : ℕ) (x : B → Bool) :
    cut (inclusion h) x ∈ C.test A e n ↔ x ∈ C.test B e n := by
  simp only [test, mem_ofPred_eq, C.value_cut ha h x e.1 e.2 (ha.2.2 e.1 e.2 he),
    read_cut h x _ he]

noncomputable def system : System (Coord I G) (G × I) G where
  admissible := C.Admissible
  owner := Sum.inr
  act := C.translate
  test := C.test
  measurable := fun A _ => C.translate_measurable A
  commutes := fun ha _ => C.translate_cut ha
  factors := fun ha _ => C.factors ha

theorem coords_empty : C.system.admissible (coords Words.Word G (∅ : Set I)) :=
  C.admissible (by intro i j _ h; exact h.elim)

theorem base {v : Filter ℕ} (hv : ∀ H ∈ v, H.Infinite) :
    ∃ ν : Distribution (coords Words.Word G (∅ : Set I)),
      C.system.Good v _ ν ∧ marginal ν (baseIndex ∅) = fair := by
  refine System.initial_law hv C.coords_empty (fun _ h => False.elim h)
    (fun a => ⟨C.mask a, fun x w => ?_⟩)
  change (read x (.inl w) ^^ C.mask a w) = _
  rw [read_mem x _ (inl_coords w ∅)]
  rfl

end Catalogue

end Idempotent_Ultrafilters.Law.Cube
