module

public import Idempotent_Ultrafilters.CodeNameGraph
public import Idempotent_Ultrafilters.CodeList
public import Idempotent_Ultrafilters.CodeSyntax

/-!
# Definability of the components of a name

All three component projections are handled by the same graph principle.
The graph is coded by a predicate on pairs, quantified in the language
of the natural numbers and sets of natural numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

variable {A α : Type} [Coded α] [Sorted α] {c : Ctx A}
  {t : A → Name ℕ} {i : A → ℕ} {φ : A → Form} {l : A → List (Name ℕ)}

private theorem D.component {b : ℕ → Form → α} {g : Name ℕ → α → α} {f : Name ℕ → α}
    (hb : ∀ i φ, f (.base i φ) = b i φ)
    (hg : ∀ t u, f (.arg t u) = g u (f t))
    (tb : ∀ {B : Type} {d : Ctx B} {j : B → ℕ} {ψ : B → Form},
      T d j → T d ψ → T d (fun a => b (j a) (ψ a)))
    (tg : ∀ {B : Type} {d : Ctx B} {u : B → Name ℕ} {x : B → α},
      T d u → T d x → T d (fun a => g (u a) (x a)))
    {y : A → α} (ht : T c t) (hy : T c y) : D c fun a => f (t a) = y a := by
  have closed {B : Type} {d : Ctx B} {X : B → Set (Name ℕ × α)} (hX : S d X) :
      D d fun a => Name.GraphClosed b g (X a) := by
    unfold Name.GraphClosed
    apply D.conj
    · apply D.all
      apply D.all
      have i := T.var (c := d) (α := ℕ)
      have ψ := T.var (c := d.num ℕ) (α := Form)
      exact ((T.base i.num ψ).pair (tb i.num ψ)).mem hX.num.num
    · apply D.all
      apply D.all
      apply D.all
      have s := T.var (c := d) (α := Name ℕ)
      have u := T.var (c := d.num (Name ℕ)) (α := Name ℕ)
      have x := T.var (c := (d.num (Name ℕ)).num (Name ℕ)) (α := α)
      exact ((s.num.num.pair x).mem hX.num.num.num).imp
        (((T.arg s.num.num u.num).pair (tg u.num x)).mem hX.num.num.num)
  simp only [Name.graph_iff hb hg]
  apply D.allSet
  exact (closed S.var).imp ((ht.set.pair hy.set).mem S.var)

theorem D.level (ht : T c t) (hi : T c i) : D c fun a => (t a).level = i a :=
  D.component (f := Name.level) (b := fun i _ => i) (g := fun _ j => j)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun h _ => h) (fun _ h => h) ht hi

theorem D.form (ht : T c t) (hφ : T c φ) : D c fun a => (t a).form = φ a :=
  D.component (f := Name.form) (b := fun _ ψ => ψ) (g := fun _ ψ => ψ)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => h) (fun _ h => h) ht hφ

theorem D.params (ht : T c t) (hl : T c l) : D c fun a => (t a).params = l a :=
  D.component (f := Name.params) (b := fun _ _ => []) (g := List.cons)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => T.nil) (fun u x => T.cons u x) ht hl

end Idempotent_Ultrafilters.Constructible
