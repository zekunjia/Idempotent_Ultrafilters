module

public import Idempotent_Ultrafilters.InternalModels

/-!
# From search to arithmetic projection

Only one specific form of abstraction is required: applying an available
functional to the rows of an internally represented numerical array gives
a real in the domain. This closure fails for the unrestricted functionals
on the computable reals, even though those functionals satisfy choice.
-/

@[expose] public section

open Encodable

namespace Idempotent_Ultrafilters.Higher.Internal

structure Numerical (D : Domain) : Prop where
  prim : ∀ f : ℕ → ℕ, Primrec f → f ∈ D.carrier
  comp : ∀ x y : D.Real, (x.val ∘ y.val) ∈ D.carrier
  pair : ∀ x y : D.Real, (fun n => Nat.pair (x.val n) (y.val n)) ∈ D.carrier

def Abstraction (D : Domain) (T : Set D.Functional) : Prop :=
  ∀ μ ∈ T, ∀ A : D.Real, ∀ rows : ℕ → D.Real,
    (∀ n m, (rows n).val m = A.val (Nat.pair n m)) →
      (fun n => μ (rows n)) ∈ D.carrier

variable {D : Domain} {T : Set D.Functional}

namespace Numerical

theorem primitive (N : Numerical D) : Truth.Primitive D :=
  Truth.primitive_of_closed N.prim fun x f hf => N.comp x ⟨f, N.prim f hf⟩

theorem search_comprehension (N : Numerical D) (S : Abstraction D T)
    {μ : D.Functional} (hm : μ ∈ T) (hμ : D.Searches μ) : Comprehension D := by
  refine ⟨N.primitive.atom, N.primitive.map, ?_⟩
  intro α β _ _ p hp
  obtain ⟨f, hf⟩ := hp
  have filter : Coded D (fun n : ℕ =>
      f.val n = 0 ∧ n.unpair.2 ∈ Set.range (encode : β → ℕ)) := by
    have c : Coded D (fun n : ℕ => f.val n = 0) := ⟨f, fun _ => Iff.rfl⟩
    exact c.conj (N.primitive.atom
      (Primcodable.mem_range_encode.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨A,hA⟩ := filter
  have hpair (n : ℕ) : Primrec (Nat.pair n) :=
    Primrec.encode_iff.mpr ((Primrec.const n).pair Primrec.id)
  let rows : ℕ → D.Real := fun n => ⟨_, N.comp A ⟨_, N.prim _ (hpair n)⟩⟩
  let k : D.Real := ⟨_, S μ hm A rows (fun _ _ => rfl)⟩
  let args : D.Real := ⟨_, N.pair ⟨_, N.prim _ Primrec.id⟩ k⟩
  have row (a : α) (i : ℕ) :
      (rows (encode a)).val i = 0 ↔
        f.val (Nat.pair (encode a) i) = 0 ∧ i ∈ Set.range (encode : β → ℕ) := by
    simpa only [Nat.unpair_pair] using! hA (Nat.pair (encode a) i)
  refine ⟨⟨_, N.comp A args⟩, fun a => ?_⟩
  change (rows (encode a)).val (μ (rows (encode a))) = 0 ↔ ∃ b, p (a,b)
  constructor
  · intro e
    obtain ⟨h, b, he⟩ := (row a _).mp e
    rw [← he] at h
    exact ⟨b, (hf (a,b)).mp h⟩
  · rintro ⟨b,hb⟩
    exact hμ _ ⟨encode b, (row a _).mpr ⟨(hf (a,b)).mpr hb, b, rfl⟩⟩

theorem comprehension (N : Numerical D) (S : Abstraction D T) (C : D.SearchChoice T)
    {U : D.Functional} (hu : U ∈ T) (hf : D.FreeUF U) : Comprehension D := by
  obtain ⟨μ, hm, hμ⟩ := D.search C hu hf
  exact N.search_comprehension S hm hμ

theorem disagreement (N : Numerical D) (S : Abstraction D T) (C : D.SearchChoice T)
    {U : D.Functional} (hu : U ∈ T) (hf : D.FreeUF U)
    {α : Type} [Primcodable α] {p : α → Test} (hp : Formula D p) (a : α) :
    ∃ x : D.Real, IsSet x ∧ ¬ (U x = 0 ↔ p a (support x)) :=
  hp.disagreement (N.comprehension S C hu hf) hf a

end Numerical

theorem recursive_numerical : Numerical recursiveReals := by
  constructor
  · exact fun _ h => h.to_comp
  · intro x y
    have hx : Computable x.val := x.property
    exact hx.comp y.property
  · intro x y
    have hx : Computable x.val := x.property
    have hy : Computable y.val := y.property
    exact Computable.encode_iff.mpr (hx.pair hy)

theorem recursive_no_abstraction : ¬ Abstraction recursiveReals Set.univ := by
  obtain ⟨F, _, hF⟩ := no_scalar_section
  intro h
  let A : recursiveReals.Real := ⟨_, recursive_numerical.prim _
    (Primrec.fst.comp Primrec.unpair)⟩
  have e (n m : ℕ) : (recursiveReals.scalar n).val m = A.val (Nat.pair n m) := by
    change n = (Nat.pair n m).unpair.1
    simp
  exact hF ⟨⟨_, h F (Set.mem_univ _) A recursiveReals.scalar e⟩, fun _ => rfl⟩

/-- Even restricting the functional domain to a single search operator
cannot restore abstraction over the computable reals. -/
theorem recursive_no_search_abstraction {μ : recursiveReals.Functional}
    (hμ : recursiveReals.Searches μ) : ¬ Abstraction recursiveReals {μ} :=
  fun h => recursiveReals_not_closed
    (recursive_numerical.search_comprehension h rfl hμ)

end Idempotent_Ultrafilters.Higher.Internal
