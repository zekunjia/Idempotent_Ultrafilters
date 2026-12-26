module

public import Idempotent_Ultrafilters.LevelSupport

/-!
# Countably many requests on names

Each solvable request costs only finitely many indices. In an increasing
union, a name whose support is included in the union is already supported
at a single finite stage.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {I : Type}

theorem cover_supports {α : Type*} [Countable α] (R : α → Name I → Prop) :
    ∃ D : Set I, D.Countable ∧ ∀ a, (∃ t, R a t) → ∃ t, t.support ⊆ D ∧ R a t := by
  let A := {a | ∃ t, R a t}
  choose t ht using fun a : A => a.property
  let D := ⋃ a : A, (t a).support
  refine ⟨D,Set.countable_iUnion (fun _ => (Name.support_finite _).countable),?_⟩
  intro a ha
  exact ⟨_,Set.subset_iUnion (fun b => (t b).support) ⟨a,ha⟩,ht ⟨a,ha⟩⟩

theorem stage_of_finite {s : ℕ → Set I} (hs : Monotone s) {B : Set I}
    (hf : B.Finite) (hb : B ⊆ ⋃ n, s n) : ∃ n, B ⊆ s n := by
  induction B, hf using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert i B _ _ ih =>
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hb (Set.mem_insert i B))
    obtain ⟨m,hm⟩ := ih (fun _ e => hb (Or.inr e))
    refine ⟨max n m,?_⟩
    rintro j (rfl|e)
    · exact hs (le_max_left _ _) hn
    · exact hs (le_max_right _ _) (hm e)

theorem stage_of_list {α : Type*} {s : ℕ → Set α} (hs : Monotone s) (l : List α)
    (hl : ∀ x ∈ l, ∃ i, x ∈ s i) : ∃ n, ∀ x ∈ l, x ∈ s n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,hn⟩ := hl a List.mem_cons_self
    obtain ⟨m,hm⟩ := ih (fun x e => hl x (List.mem_cons_of_mem _ e))
    refine ⟨max n m,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|e
    · exact hs (le_max_left _ _) hn
    · exact hs (le_max_right _ _) (hm x e)

theorem list_preimage {α : Type*} {A : Set α} (l : List α) (hl : ∀ x ∈ l, x ∈ A) :
    ∃ m : List A, m.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨m,rfl⟩ := ih fun _ e => hl _ (List.mem_cons_of_mem _ e)
    exact ⟨⟨x,hl _ List.mem_cons_self⟩ :: m,rfl⟩

end Idempotent_Ultrafilters.Constructible
