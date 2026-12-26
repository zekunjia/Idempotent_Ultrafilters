module

public import Idempotent_Ultrafilters.Basic

/-!
# Two-sorted definitions and transfer with fixed domains

The two sorts are always the natural numbers and all their subsets. Only the
collection of available relations on finite tuples may grow. The transfer
argument uses concrete closure properties of the smaller collection. It does
not construct set-theoretic models or assume that every family is available.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Mixed

abbrev Family := Set (Set ℕ)
abbrev Tuple (n r : ℕ) := (Fin n → ℕ) × (Fin r → Set ℕ)

variable {n r m s : ℕ}

/-- Number terms with exactly the indicated supply of variable slots. -/
inductive Term (n : ℕ) where
  | var (i : Fin n)
  | zero
  | one
  | add (t u : Term n)
  | mul (t u : Term n)

def Term.eval (a : Fin n → ℕ) : Term n → ℕ
  | .var i => a i
  | .zero => 0
  | .one => 1
  | .add t u => t.eval a + u.eval a
  | .mul t u => t.eval a * u.eval a

/-- Ordinary atoms, independent of the additional predicate on sets. -/
inductive Atom (n r : ℕ) where
  | eq (t u : Term n)
  | lt (t u : Term n)
  | mem (t : Term n) (i : Fin r)
  | same (i j : Fin r)

def Atom.eval (v : Tuple n r) : Atom n r → Prop
  | .eq t u => t.eval v.1 = u.eval v.1
  | .lt t u => t.eval v.1 < u.eval v.1
  | .mem t i => t.eval v.1 ∈ v.2 i
  | .same i j => v.2 i = v.2 j

/-- Each binder adds a slot at the front of the appropriate tuple. -/
inductive Formula : ℕ → ℕ → Type where
  | atom {n r : ℕ} (a : Atom n r) : Formula n r
  | query {n r : ℕ} (i : Fin r) : Formula n r
  | neg {n r : ℕ} (φ : Formula n r) : Formula n r
  | conj {n r : ℕ} (φ ψ : Formula n r) : Formula n r
  | exNat {n r : ℕ} (φ : Formula (n+1) r) : Formula n r
  | exSet {n r : ℕ} (φ : Formula n (r+1)) : Formula n r

def push {α : Type} (x : α) (v : Fin n → α) : Fin (n+1) → α :=
  Fin.cons (α := fun _ => α) x v

def Formula.eval (w : Family) : {n r : ℕ} → Formula n r → Tuple n r → Prop
  | _, _, .atom a, v => a.eval v
  | _, _, .query i, v => v.2 i ∈ w
  | _, _, .neg φ, v => ¬ φ.eval w v
  | _, _, .conj φ ψ, v => φ.eval w v ∧ ψ.eval w v
  | _, _, .exNat φ, v => ∃ k : ℕ, φ.eval w (push k v.1, v.2)
  | _, _, .exSet φ, v => ∃ X : Set ℕ, φ.eval w (v.1, push X v.2)

/-- The first set slot is the input; the other slots hold finite parameters. -/
def Definable (w D : Family) : Prop :=
  ∃ (n r : ℕ) (φ : Formula n (r+1)) (c : Fin n → ℕ) (b : Fin r → Set ℕ),
    D = {X | φ.eval w (c, push X b)}

/-- Reindexing a finite tuple allows repeated variables and fixed parameters
of the matching sort, not arbitrary functions of the tuple. -/
def reindex (σ : Fin n → Fin m ⊕ ℕ) (τ : Fin r → Fin s ⊕ Set ℕ)
    (v : Tuple m s) : Tuple n r :=
  (fun i => Sum.elim v.1 id (σ i), fun i => Sum.elim v.2 id (τ i))

/-- Available relations on tuples. Both projections use the entire common sort. -/
structure Store where
  has : {n r : ℕ} → Set (Tuple n r) → Prop
  atom : ∀ {n r} (a : Atom n r), has {v | a.eval v}
  pull : ∀ {n r m s} {A : Set (Tuple n r)}, has A →
    ∀ (σ : Fin n → Fin m ⊕ ℕ) (τ : Fin r → Fin s ⊕ Set ℕ), has (reindex σ τ ⁻¹' A)
  compl : ∀ {n r} {A : Set (Tuple n r)}, has A → has Aᶜ
  inter : ∀ {n r} {A B : Set (Tuple n r)}, has A → has B → has (A ∩ B)
  projNat : ∀ {n r} {A : Set (Tuple (n+1) r)}, has A →
    has {v : Tuple n r | ∃ k : ℕ, (push k v.1, v.2) ∈ A}
  projSet : ∀ {n r} {A : Set (Tuple n (r+1))}, has A →
    has {v : Tuple n r | ∃ X : Set ℕ, (v.1, push X v.2) ∈ A}

def Store.Contains (K : Store) (D : Family) : Prop :=
  K.has {v : Tuple 0 1 | v.2 0 ∈ D}

variable {K L : Store} {w D : Family}

/-- Induction on the syntax, with queries obtained by coordinate projection. -/
theorem Store.satisfaction (hw : K.Contains w) (φ : Formula n r) :
    K.has {v | φ.eval w v} := by
  induction φ with
  | atom a => exact K.atom a
  | @query n r i =>
    exact K.pull hw (Fin.elim0 : Fin 0 → Fin n ⊕ ℕ) (fun _ => Sum.inl i)
  | neg _ ih => exact K.compl ih
  | conj _ _ ih jh => exact K.inter ih jh
  | exNat _ ih => exact K.projNat ih
  | exSet _ ih => exact K.projSet ih

theorem Store.of_definable (hw : K.Contains w) (h : Definable w D) :
    K.Contains D := by
  obtain ⟨n, r, φ, c, b, rfl⟩ := h
  let σ : Fin n → Fin 0 ⊕ ℕ := fun i => .inr (c i)
  let τ : Fin (r+1) → Fin 1 ⊕ Set ℕ := push (.inl 0) (fun i => .inr (b i))
  have e (v : Tuple 0 1) : reindex σ τ v = (c, push (v.2 0) b) := by
    refine Prod.ext rfl ?_
    funext i
    cases i using Fin.cases <;> rfl
  have hφ := K.pull (Store.satisfaction hw φ) σ τ
  rw [show reindex σ τ = (fun v : Tuple 0 1 => (c, push (v.2 0) b)) from funext e] at hφ
  exact hφ

def members (U : Ultrafilter ℕ) : Family := {X | X ∈ U}

/-- Exclusion of all definable free idempotents, with either sort of parameter. -/
def AvoidsMixed (U : Ultrafilter ℕ) : Prop :=
  ∀ V : Ultrafilter ℕ, Free V → Idempotent V → ¬ Definable (members U) (members V)

/-- Restrict candidate ultrafilters to those available in the collection. -/
def Store.AvoidsMixedIn (K : Store) (U : Ultrafilter ℕ) : Prop :=
  ∀ V : Ultrafilter ℕ, K.Contains (members V) → Free V → Idempotent V →
    ¬ Definable (members U) (members V)

variable {U V : Ultrafilter ℕ}

theorem Store.absolute (hu : K.Contains (members U)) : K.AvoidsMixedIn U ↔ AvoidsMixed U := by
  constructor
  · exact fun h V hf hi hd => h V (Store.of_definable hu hd) hf hi hd
  · exact fun h V _ => h V

/-- An extension can add new families but not new definitions from an old
predicate with the two sorts fixed. -/
theorem transfer (he : ∀ A, K.Contains A → L.Contains A) (hu : K.Contains (members U))
    (hn : ¬ ∃ V : Ultrafilter ℕ, K.Contains (members V) ∧ Free V ∧ Idempotent V) :
    (∀ A, Definable (members U) A → K.Contains A) ∧ K.AvoidsMixedIn U ∧ L.AvoidsMixedIn U ∧ AvoidsMixed U := by
  have hk : K.AvoidsMixedIn U := fun V hv hf hi => (hn ⟨V, hv, hf, hi⟩).elim
  have h := (Store.absolute hu).mp hk
  exact ⟨fun _ => Store.of_definable hu, hk, (Store.absolute (he _ hu)).mpr h, h⟩

theorem self_definable (w : Family) : Definable w w :=
  ⟨0, 0, .query 0, Fin.elim0, Fin.elim0, rfl⟩

theorem self_fails (hf : Free U) (hi : Idempotent U) : ¬ AvoidsMixed U :=
  fun h => h U hf hi (self_definable _)

/-- If the extension contains a free idempotent, it is new. Its own
predicate defeats exclusion, while the old free ultrafilter still witnesses it. -/
theorem contrast (he : ∀ A, K.Contains A → L.Contains A)
    (hu : K.Contains (members U)) (hfu : Free U)
    (hn : ¬ ∃ V : Ultrafilter ℕ, K.Contains (members V) ∧ Free V ∧ Idempotent V)
    (hv : L.Contains (members V)) (hfv : Free V) (hi : Idempotent V) :
    (∃ W : Ultrafilter ℕ, L.Contains (members W) ∧ Free W ∧ L.AvoidsMixedIn W) ∧
    ¬ K.Contains (members V) ∧ ¬ L.AvoidsMixedIn V :=
  ⟨⟨U, he _ hu, hfu, (transfer he hu hn).2.2.1⟩,
   fun h => hn ⟨V, h, hfv, hi⟩,
   fun h => self_fails hfv hi ((Store.absolute hv).mp h)⟩

/-- Syntactic absence of the additional unary predicate. -/
def Formula.Plain : {n r : ℕ} → Formula n r → Prop
  | _, _, .atom _ => True
  | _, _, .query _ => False
  | _, _, .neg φ => φ.Plain
  | _, _, .conj φ ψ => φ.Plain ∧ ψ.Plain
  | _, _, .exNat φ => φ.Plain
  | _, _, .exSet φ => φ.Plain

theorem Formula.independent {φ : Formula n r} (hp : φ.Plain)
    (w w' : Family) (v : Tuple n r) : φ.eval w v ↔ φ.eval w' v := by
  induction φ with
  | atom _ => exact Iff.rfl
  | query _ => exact False.elim hp
  | neg _ ih => exact not_congr (ih hp v)
  | conj _ _ ih jh => exact and_congr (ih hp.1 v) (jh hp.2 v)
  | exNat _ ih => exact exists_congr fun k => ih hp (push k v.1, v.2)
  | exSet _ ih => exact exists_congr fun X => ih hp (v.1, push X v.2)

/-- There are no parameter slots other than the input itself, and the
formula does not mention the additional predicate. -/
def ParameterFree (D : Family) : Prop :=
  ∃ φ : Formula 0 1, φ.Plain ∧ D = {X | φ.eval ∅ (Fin.elim0, push X Fin.elim0)}

theorem ParameterFree.definable (h : ParameterFree D) (w : Family) : Definable w D := by
  obtain ⟨φ, hp, rfl⟩ := h
  refine ⟨0, 0, φ, Fin.elim0, Fin.elim0, ?_⟩
  ext X
  exact Formula.independent hp ∅ w _

theorem no_witness (hf : Free V) (hi : Idempotent V) (h : ParameterFree (members V)) :
    ¬ ∃ U : Ultrafilter ℕ, Free U ∧ AvoidsMixed U :=
  fun ⟨_, _, hq⟩ => hq V hf hi (h.definable _)

end Idempotent_Ultrafilters.Mixed
