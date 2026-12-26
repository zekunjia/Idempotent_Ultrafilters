module

public import Idempotent_Ultrafilters.LevelNaturalOrder

/-!
# Serialization and lexicographic order by inductive closure

A serialization is tested by a table of operations on arbitrary suffixes:
serializing a binary node amounts to prefixing its right child, its left
child, and then its own marker. This allows the table to avoid any
assumption that concatenation is a primitive symbol.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

abbrev Tokens := List (ℕ × ℕ)

def WriteClosed (H : Set (Name ℕ × Tokens × Tokens)) : Prop :=
  (∀ i φ a, (Name.base i φ,a,(i,φ.number + 1) :: a) ∈ H) ∧
  ∀ (s t : Name ℕ) i a b c, s.level = i → (t,a,b) ∈ H → (s,b,c) ∈ H →
    (Name.arg s t,a,(i,0) :: c) ∈ H

theorem word_iff (t : Name ℕ) (w : Tokens) :
    t.word = w ↔ ∀ H, WriteClosed H → (t,[],w) ∈ H := by
  constructor
  · rintro rfl H hH
    suffices ∀ a : Tokens, (t,a,t.word ++ a) ∈ H by simpa using this []
    induction t with
    | base i φ => exact hH.1 i φ
    | arg s t ih jh =>
      intro a
      simp only [Name.word, List.cons_append, List.append_assoc]
      exact hH.2 s t s.level a _ _ rfl (jh a) (ih _)
  · intro h
    have hc : WriteClosed {p | p.1.word ++ p.2.1 = p.2.2} := by
      refine ⟨fun _ _ _ => rfl,?_⟩
      rintro s t _ a b c rfl (h₁ : t.word ++ a = b) (h₂ : s.word ++ b = c)
      change (s.arg t).word ++ a = (s.level,0) :: c
      simp only [Name.word, List.cons_append, List.append_assoc, h₁, h₂]
    simpa using h _ hc

variable {α : Type}

def LengthClosed (H : Set (List α × ℕ)) : Prop :=
  ([],0) ∈ H ∧ ∀ x l n, (l,n) ∈ H → (x :: l,n+1) ∈ H

theorem length_iff (l : List α) (n : ℕ) :
    l.length = n ↔ ∀ H, LengthClosed H → (l,n) ∈ H := by
  constructor
  · rintro rfl H ⟨hz,hs⟩
    induction l with
    | nil => exact hz
    | cons x l ih => exact hs x l _ ih
  · intro h
    exact h {p | p.1.length = p.2} ⟨rfl,fun _ _ _ e => congrArg Nat.succ e⟩

def LexClosed (r : Set ℕ) (H : Set (Tokens × Tokens)) : Prop :=
  (∀ x l, ([],x :: l) ∈ H) ∧
  (∀ i j k m l u, (L r i k ∨ (i = k ∧ j < m)) → ((i,j) :: l,(k,m) :: u) ∈ H) ∧
  ∀ x l u, (l,u) ∈ H → (x :: l,x :: u) ∈ H

theorem lex_iff (r : Set ℕ) (l u : Tokens) :
    List.Lex (Prod.Lex (L r) (· < ·)) l u ↔ ∀ H, LexClosed r H → (l,u) ∈ H := by
  constructor
  · intro h H hH
    induction h with
    | nil => exact hH.1 _ _
    | rel h => exact hH.2.1 _ _ _ _ _ _ (Prod.lex_def.mp h)
    | cons _ ih => exact hH.2.2 _ _ _ ih
  · intro h
    exact h {p | List.Lex (Prod.Lex (L r) (· < ·)) p.1 p.2}
      ⟨fun _ _ => List.Lex.nil,fun _ _ _ _ _ _ h => List.Lex.rel (Prod.lex_def.mpr h),
        fun _ _ _ h => List.Lex.cons h⟩

def Prior (r : Set ℕ) (x y : Name ℕ) : Prop :=
  L r x.level y.level ∨ (x.level = y.level ∧
    List.Shortlex (Prod.Lex (L r) (· < ·)) x.word y.word)

theorem prior_iff {r : Set ℕ} (h : NatOrder r) (x y : Name ℕ) :
    Prior r x y ↔ @Name.Before ℕ h.order x y := Iff.rfl

end Idempotent_Ultrafilters.Constructible
