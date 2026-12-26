module

public import Idempotent_Ultrafilters.LawCubeCatalogue
public import Idempotent_Ultrafilters.LawCubeTransport

/-!
# One term at a time in an invariant system of equations

For a new term all immediate answers are already available. Its equation
therefore supplies a Borel bit test on the old coordinates. The joint law
can be reindexed as a law on the enlarged initial segment without changing
either the old marginal or the action.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace Idempotent_Ultrafilters.Law.Cube.Catalogue

variable {I G : Type*} [LinearOrder I] [AddCommGroup G] (C : Catalogue I G)
    {A : Set (Coord I G)}

theorem translate_zero (x : A → Bool) : C.translate A 0 x = x := by
  funext k
  rcases k with ⟨w|⟨g,i⟩,hk⟩
  · change (read x (.inl w) ^^ C.mask 0 w) = _
    rw [C.mask_zero, read_mem x _ hk]
    simp
  · change read x (.inr (g+0,i)) = _
    rw [add_zero, read_mem x _ hk]

theorem shift_translate (ha : C.Admissible A) (a g : G) (x : A → Bool) :
    C.shifted g (C.translate A a x) = C.shifted (g+a) x := by
  funext w
  unfold shifted
  rw [read_mem _ _ (ha.1 w)]
  change ((read x (.inl w) ^^ C.mask a w) ^^ C.mask g w) = _
  rw [add_comm g a, C.mask_add, Bool.xor_assoc]

theorem read_translate (a g : G) (i : I) (x : A → Bool) (hk : Sum.inr (g,i) ∈ A) :
    read (C.translate A a x) (.inr (g,i)) = read x (.inr (g+a,i)) := by
  rw [read_mem _ _ hk]
  rfl

theorem translate_add (ha : C.Admissible A) (a b : G) (x : A → Bool) :
    C.translate A (a+b) x = C.translate A a (C.translate A b x) := by
  funext k
  rcases k with ⟨w|⟨g,i⟩,hk⟩
  · exact congrFun (C.shift_translate ha b a x).symm w
  · change read x (.inr (g+(a+b),i)) = read (C.translate A b x) (.inr (g+a,i))
    rw [C.read_translate _ _ _ _ (ha.2.1 g i hk a), add_assoc]

theorem value_translate (ha : C.Admissible A) (a g : G) (i : I)
    (hc : ∀ n j, C.index i n = some j → Sum.inr (g,j) ∈ A) (n : ℕ) (x : A → Bool) :
    C.value A i g n (C.translate A a x) = C.value A i (g+a) n x := by
  have e : C.answers g i (C.translate A a x) = C.answers (g+a) i x := by
    funext m
    unfold answers
    cases hm : C.index i m with
    | none => rfl
    | some j => exact C.read_translate a g j x (hc m j hm)
  unfold value
  rw [C.shift_translate ha, e]

def move (ha : C.Admissible A) (a : G) (e : C.system.active A) : C.system.active A :=
  ⟨(e.val.1+a,e.val.2),ha.2.1 _ _ e.property a⟩

theorem test_translate (ha : C.Admissible A) (a : G) (e : C.system.active A)
    (n : ℕ) (x : A → Bool) :
    C.translate A a x ∈ C.test A e.val n ↔ x ∈ C.test A (C.move ha a e).val n := by
  rcases e with ⟨⟨g,i⟩,hg⟩
  change C.value A i g n (C.translate A a x) = read (C.translate A a x) (.inr (g,i)) ↔
    C.value A i (g+a) n x = read x (.inr (g+a,i))
  rw [C.value_translate ha a g i (ha.2.2 g i hg), C.read_translate a g i x hg]

abbrev Before (G : Type*) (i : I) := coords Words.Word G (Iio i)
abbrev Through (G : Type*) (i : I) := coords Words.Word G (Iic i)

def append (i : I) (z : Pair (Before G i) G) (k : Through G i) : Bool :=
  Sum.elim (fun w => z.1 (baseIndex (Iio i) w))
    (fun e => if h : e.2 < i then z.1 ⟨.inr e,h⟩ else z.2 e.1) k.val

omit [AddCommGroup G] in
theorem append_measurable (i : I) : Measurable (append (G := G) i) := by
  apply Measurable.of_eval
  rintro ⟨w|⟨g,j⟩,hk⟩
  · exact (measurable_pi_apply (baseIndex (Iio i) w)).comp measurable_fst
  · by_cases h : j < i
    · simp only [append, Sum.elim_inr, dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [append, Sum.elim_inr, dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd

omit [AddCommGroup G] in
theorem append_cut (i : I) (z : Pair (Before G i) G) :
    cut (inclusion (coords_mono Iio_subset_Iic_self)) (append i z) = z.1 := by
  funext k
  rcases k with ⟨w|⟨g,j⟩,hk⟩
  · rfl
  · change (if h : j < i then z.1 ⟨.inr (g,j),h⟩ else z.2 g) = _
    rw [dite_eq_left (show j < i from hk)]

omit [AddCommGroup G] in
theorem append_fresh (i : I) (z : Pair (Before G i) G) (g : G) :
    read (append i z) (.inr (g,i)) = z.2 g := by
  rw [read_mem _ _ (show Sum.inr (g,i) ∈ Through G i from le_rfl)]
  simp [append]

theorem append_equivariant (i : I) (a : G) (z : Pair (Before G i) G) :
    C.translate (Through G i) a (append i z) =
      append i (act (C.translate (Before G i)) (fun a g => g+a) a z) := by
  let z' := act (C.translate (Before G i)) (fun a g => g+a) a z
  let h : Before G i ⊆ Through G i := coords_mono Iio_subset_Iic_self
  have e : cut (inclusion h) (C.translate (Through G i) a (append i z)) =
      cut (inclusion h) (append i z') := by
    rw [C.translate_cut (C.admissible (IsLowerSet.Iio i)) h, append_cut, append_cut]
    rfl
  funext k
  rcases k with ⟨w|⟨g,j⟩,hk⟩
  · exact congrFun e ⟨.inl w,trivial⟩
  · rcases lt_or_eq_of_le (show j ≤ i from hk) with hj|rfl
    · exact congrFun e ⟨.inr (g,j),hj⟩
    · have he := C.read_translate a g j (append j z) hk
      rw [read_mem _ _ hk, append_fresh] at he
      have he' := append_fresh j z' g
      rw [read_mem _ _ hk] at he'
      exact he.trans he'.symm

theorem append_test (i : I) (e : C.system.active (Through G i)) :
    (∃ f : C.system.active (Before G i), ∀ n (z : Pair (Before G i) G),
      z.1 ∈ C.test (Before G i) f.val n → append i z ∈ C.test (Through G i) e.val n) ∨
    (∃ g, ∀ n (z : Pair (Before G i) G),
      C.value (Before G i) i g n z.1 = z.2 g → append i z ∈ C.test (Through G i) e.val n) := by
  let h : Before G i ⊆ Through G i := coords_mono Iio_subset_Iic_self
  have ha : C.Admissible (Before G i) := C.admissible (IsLowerSet.Iio i)
  rcases e with ⟨⟨g,j⟩,hk⟩
  rcases lt_or_eq_of_le (show j ≤ i from hk) with hj|rfl
  · left
    refine ⟨⟨(g,j),hj⟩,fun n z hz => ?_⟩
    apply (C.factors ha h (g,j) hj n (append i z)).mp
    rw [append_cut]
    exact hz
  · right
    refine ⟨g,fun n z hz => ?_⟩
    have hv := C.value_cut ha h (append j z) g j
      (fun m t ht => C.earlier j m t ht) n
    rw [append_cut] at hv
    change C.value (Through G j) j g n (append j z) = read (append j z) (.inr (g,j))
    rw [← hv, append_fresh]
    exact hz

theorem step {v : Filter ℕ} (i : I) {p : Distribution (coords Words.Word G (Iio i))}
    (hp : C.system.Good v (coords Words.Word G (Iio i)) p) :
    ∃ q, C.system.Good v (coords Words.Word G (Iic i)) q ∧
      Preserves (coords_mono Iio_subset_Iic_self) p q := by
  let A := Before G i
  let B := Through G i
  have ha : C.Admissible A := hp.1
  have hr : Recurs p v (fun e : C.system.active A => C.test A e.val) := hp.2.2
  have hv : ∀ a, p.map (C.translate A a) = p := hp.2.1
  obtain ⟨π, he, hi, hw⟩ := cube_successor
    (σ := fun a g => g+a) (θ := C.value A i) (ρ := C.move ha)
    C.exp C.translate_zero (C.translate_add ha) (C.translate_measurable A)
    (C.translate_continuous A) hv (fun e => C.test_measurable A e.val) hr
    (C.test_translate ha) (fun g => C.value_measurable A i g)
    (fun a g => C.value_translate ha a g i (fun n j hj => C.earlier i n j hj))
  have hj := append_measurable (G := G) i
  refine ⟨π.map (append i), ⟨C.admissible (IsLowerSet.Iic i), fun a => ?_, ?_⟩,
    marginal_join hj he (append_cut i)⟩
  · have hm : Measurable (act (C.translate A) (fun a g => g+a) a) :=
      ((C.translate_measurable A a).comp measurable_fst).prodMk
        (Measurable.of_eval fun g => (measurable_pi_apply (g+a)).comp measurable_snd)
    exact invariant_join hj hm (C.translate_measurable B a) (hi a) (C.append_equivariant i a)
  · exact recurs_join hj (fun e : C.system.active B => C.test_measurable B e.val) hw
      (C.append_test i)

end Idempotent_Ultrafilters.Law.Cube.Catalogue
