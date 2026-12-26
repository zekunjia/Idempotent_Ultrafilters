module

public import Idempotent_Ultrafilters.CodeTerms
public import Idempotent_Ultrafilters.PrimaryExtra
public import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Number quantifiers and set parameters

In the two-sorted language we restrict both the binders and the atoms:
there is no quantification over sets, and no atom testing membership
in a family. The set variables are free parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters

namespace Mixed.Formula

def Ordinary : {n r : ℕ} → Formula n r → Prop
  | _, _, .atom _ => True
  | _, _, .query _ | _, _, .exSet _ => False
  | _, _, .neg p | _, _, .exNat p => p.Ordinary
  | _, _, .conj p q => p.Ordinary ∧ q.Ordinary

theorem Ordinary.plain {n r : ℕ} {p : Formula n r} (h : p.Ordinary) : p.Plain := by
  induction p with
  | atom _ => trivial
  | query _ | exSet => exact h.elim
  | neg _ ih | exNat _ ih => exact ih h
  | conj _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

end Mixed.Formula

namespace Primary.Graph

open Constructible (Ctx T S)
open Mixed (Tuple push)

variable {A : Type} {c : Ctx A} {P Q : A → Prop}
  {x y z b : A → ℕ} {X : A → Set ℕ}

/-- Slot environments allow the numerical parameters to vary as terms,
while the formula remains fixed. -/
def D (c : Ctx A) (P : A → Prop) :=
  ∃ φ : Mixed.Formula c.n c.r, φ.Ordinary ∧ ∀ a v, c.env a v → (P a ↔ φ.eval ∅ v)

theorem D.congr (h : D c P) (e : ∀ a, Q a ↔ P a) : D c Q :=
  (show Q = P from funext fun a => propext (e a)).symm ▸ h

theorem D.neg (h : D c P) : D c fun a => ¬ P a := by
  obtain ⟨φ,hp,e⟩ := h
  exact ⟨.neg φ,hp,fun a v hv => not_congr (e a v hv)⟩

theorem D.conj (h : D c P) (k : D c Q) : D c fun a => P a ∧ Q a := by
  obtain ⟨φ,hp,e⟩ := h
  obtain ⟨ψ,hq,d⟩ := k
  exact ⟨.conj φ ψ,⟨hp,hq⟩,fun a v hv => and_congr (e a v hv) (d a v hv)⟩

theorem D.imp (h : D c P) (k : D c Q) : D c fun a => P a → Q a :=
  (h.conj k.neg).neg.congr fun _ => by tauto

theorem D.ex {R : A → ℕ → Prop}
    (h : D (c.num ℕ) fun a => R a.1 a.2) : D c fun a => ∃ i, R a i := by
  obtain ⟨φ,hp,e⟩ := h
  exact ⟨.exNat φ,hp,fun a v hv =>
    exists_congr fun i => e (a,i) (push i v.1,v.2) ⟨hv,rfl⟩⟩

theorem D.all {R : A → ℕ → Prop}
    (h : D (c.num ℕ) fun a => R a.1 a.2) : D c fun a => ∀ i, R a i :=
  (D.ex (R := fun a i => ¬ R a i) h.neg).neg.congr fun _ => by simp

theorem D.eq (a : T c x) (b : T c y) : D c fun v => x v = y v := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨u,hu⟩ := b
  refine ⟨.atom (.eq t u),trivial,fun v w hw => ?_⟩
  rw [Mixed.Formula.eval,Mixed.Atom.eval,ht _ _ hw,hu _ _ hw]
  rfl

theorem D.lt (a : T c x) (b : T c y) : D c fun v => x v < y v := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨u,hu⟩ := b
  refine ⟨.atom (.lt t u),trivial,fun v w hw => ?_⟩
  rw [Mixed.Formula.eval,Mixed.Atom.eval,ht _ _ hw,hu _ _ hw]
  rfl

theorem D.mem (a : T c x) (b : S c X) : D c fun v => x v ∈ X v := by
  obtain ⟨t,ht⟩ := a
  obtain ⟨i,hi⟩ := b
  refine ⟨.atom (.mem t i),trivial,fun v w hw => ?_⟩
  rw [Mixed.Formula.eval,Mixed.Atom.eval,ht _ _ hw]
  exact hi v w hw _

theorem D.pair (a : T c x) (d : T c y) (e : T c z) :
    D c fun v => Nat.pair (x v) (y v) = z v := by
  refine ((D.lt a d).imp (D.eq ((d.mul d).add a) e) |>.conj
    ((D.lt a d).neg.imp (D.eq (((a.mul a).add a).add d) e))).congr fun v => ?_
  unfold Nat.pair
  split <;> simp [*]

/-- Remainder decoding of a finite computation, with the two parts of
a Gödel code stored separately. -/
def entry (a b i : ℕ) : ℕ := a % ((i + 1) * b + 1)

theorem D.entry (a : T c x) (d : T c b) (i : T c y) (e : T c z) :
    D c fun v => Graph.entry (x v) (b v) (y v) = z v := by
  let m := fun v => (y v + 1) * b v + 1
  have tm : T c m := ((i.add (T.const 1)).mul d).add (T.const 1)
  have w : D c fun v => z v < m v ∧ ∃ q, z v + m v * q = x v := by
    apply (D.lt e tm).conj
    apply D.ex
    exact D.eq (e.num.add (tm.num.mul T.var)) a.num
  apply w.congr
  intro v
  constructor
  · intro g
    rw [← g]
    exact ⟨Nat.mod_lt _ (Nat.succ_pos _),_,Nat.mod_add_div _ _⟩
  · rintro ⟨l,q,eqn⟩
    change x v % m v = z v
    rw [← eqn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

def table (f : ℕ → ℕ) := Bases.pack (fun i => {f i})

theorem table_iff (f : ℕ → ℕ) (i j : ℕ) : Bases.cell i j ∈ table f ↔ f i = j := by
  change j ∈ Bases.row (Bases.pack (fun i => {f i})) i ↔ _
  rw [Bases.row_pack,Set.mem_singleton_iff,eq_comm]

/-- An input can be supplied by its graph or by an ordinary set with
the zero-set convention. -/
inductive Read (c : Ctx A) : (A → ℕ → ℕ) → Prop where
  | graph {f : A → ℕ → ℕ} (a : S c fun v => table (f v)) : Read c f
  | zeros {X : A → Set ℕ} (a : S c X) :
      Read c (fun v => Term.digit ∘ bits (X v))

variable {f : A → ℕ → ℕ}

theorem Read.num (a : Read c f) : Read (c.num ℕ) fun v => f v.1 := by
  cases a with
  | graph h => exact .graph h.num
  | zeros h => exact .zeros h.num

theorem Read.test (a : Read c f) (i : T c x) (e : T c y) :
    D c fun v => f v (x v) = y v := by
  cases a with
  | graph h => exact (D.mem (i.cell e) h).congr fun _ => (table_iff ..).symm
  | @zeros X h =>
    refine (((D.mem i h).imp (D.eq (T.const 0) e)).conj
      ((D.mem i h).neg.imp (D.eq (T.const 1) e))).congr fun v => ?_
    by_cases g : x v ∈ X v
    · simp [Term.digit,g]
    · simp [Term.digit,g]

end Primary.Graph

end Idempotent_Ultrafilters
