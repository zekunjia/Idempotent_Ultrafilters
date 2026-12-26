module

public import Idempotent_Ultrafilters.InternalHolds

/-!
# Concrete domains and faithfulness of satisfaction codes

The prefix syntax parses uniquely even with arbitrary trailing data.
Consequently every base has a satisfaction table in the full domain.
At the other extreme, the domain of computable reals admits primitive
substitutions but fails arithmetic projection and the truth scheme.
-/

@[expose] public section

open Encodable

namespace Idempotent_Ultrafilters.Higher.Internal.Truth

theorem Term.code_injective : Function.Injective Term.code := by
  intro t
  induction t <;> intro u h <;> cases u <;>
    simp [Term.code, Nat.pair_eq_pair] at h <;> grind

theorem Term.code_eq {t u : Term} : t.code = u.code ↔ t = u :=
  Term.code_injective.eq_iff

theorem Expr.parse (p : Expr) :
    ∀ (q : Expr) (s t : Program), p.code ++ s = q.code ++ t → p = q ∧ s = t := by
  induction p <;> intro q s t h <;> cases q <;>
    simp [Expr.code, List.append_assoc, Nat.pair_eq_pair, Term.code_eq] at h
  all_goals grind

theorem Expr.code_injective : Function.Injective Expr.code := by
  intro p q e
  exact (p.parse q [] [] (by rw [e])).1

def fullDomain : Domain where
  carrier := Set.univ
  const_mem := fun _ => Set.mem_univ _
  bar_mem := fun _ _ => Set.mem_univ _
  cap_mem := fun _ _ _ _ => Set.mem_univ _
  sign_mem := fun _ _ => Set.mem_univ _
  detect_mem := fun _ _ => Set.mem_univ _

theorem full_coded {α : Type} [Primcodable α] (p : α → Prop) : Coded fullDomain p := by
  classical
  let f := fun n : ℕ => if ∃ a, encode a = n ∧ p a then 0 else 1
  exact ⟨⟨f, Set.mem_univ _⟩, fun a => by simp [f, encode_injective.eq_iff]⟩

theorem full_comprehension : Comprehension fullDomain :=
  ⟨fun _ => full_coded _, fun _ _ => full_coded _, fun _ => full_coded _⟩

theorem full_truth : TruthSets fullDomain := by
  intro B _
  let T : Table := fun z => ∃ p : Expr, p.code = z.1 ∧ p.eval B B z.2
  exact ⟨T, full_coded _, sat_of_sound (fun _ _ => by simp [T, Expr.code_injective.eq_iff])⟩

theorem prim_lift {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, g (encode a) = f a := by
  have h := Primrec.option_getD.comp
    ((Primrec.option_map₁ hf).comp Primrec.decode) (Primrec.const 0)
  exact ⟨_, h, fun _ => by simp⟩

theorem primitive_of_closed {D : Domain}
    (h : ∀ f : ℕ → ℕ, Primrec f → f ∈ D.carrier)
    (g : ∀ x : D.Real, ∀ f : ℕ → ℕ, Primrec f → (x.val ∘ f) ∈ D.carrier) :
    Primitive D := by
  constructor
  · intro α _ p hp
    classical
    obtain ⟨f, hf, he⟩ :=
      prim_lift (Primrec.ite hp (Primrec.const (0 : ℕ)) (Primrec.const 1))
    exact ⟨⟨f,h _ hf⟩, fun _ => by simp [he]⟩
  · intro α β _ _ p f hp hf
    obtain ⟨x,hx⟩ := hp
    obtain ⟨k,hk,he⟩ := prim_lift (Primrec.encode.comp hf)
    exact ⟨⟨_,g x k hk⟩, fun a => by simp [he, hx]⟩

theorem recursive_primitive : Primitive recursiveReals := by
  refine primitive_of_closed (fun _ h => h.to_comp) ?_
  intro x k hk
  have hx : Computable x.val := x.property
  exact hx.comp hk.to_comp

theorem recursive_not_truth : ¬ TruthSets recursiveReals :=
  fun h => recursiveReals_not_closed (comprehension_of_truth recursive_primitive h)

theorem recursive_disagreement {B : Rel} (h : Coded recursiveReals B)
    (p : Expr) (n : ℕ) :
    ∃ x : recursiveReals.Real, IsSet x ∧
      ¬ (recursiveUF x = 0 ↔ Holds recursiveReals B p n (support x)) :=
  disagreement recursive_primitive recursiveUF_free h p n

end Idempotent_Ultrafilters.Higher.Internal.Truth
