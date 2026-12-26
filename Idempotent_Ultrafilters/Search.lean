module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Computability.PartrecCode

/-!
# Free functionals on restricted domains

The number sort is standard. Neither the real sort nor the functional sort
in the search argument is assumed full. The only choice principle used is
the instance for a displayed quantifier-free matrix.

A concrete example takes the computable functions as the real sort and
all maps on that sort as the functional sort. Functional choice then holds
even though scalar sections need not belong to the real sort.
-/

@[expose] public section

open Set Filter

namespace Idempotent_Ultrafilters.Higher

/-- Zero is the positive answer. This recursion starts with a negative
answer and switches to zero when a zero of the input has been seen. -/
def detect (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 1 fun i b => min (f i) b

theorem detect_zero (f : ℕ → ℕ) (n : ℕ) : detect f n = 0 ↔ ∃ i < n, f i = 0 := by
  induction n with
  | zero => simp [detect]
  | succ n ih =>
    change min (f n) (detect f n) = 0 ↔ _
    rw [Nat.min_eq_zero_iff, ih]
    constructor
    · rintro (h|⟨i, hi, h⟩)
      · exact ⟨n, Nat.lt_succ_self _, h⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
      · exact .inr ⟨_, h', h⟩
      · exact .inl h

/-- The part of the type-one domain used by the free-functional clauses
and the search argument. -/
structure Domain where
  carrier : Set (ℕ → ℕ)
  const_mem : ∀ n, (fun _ => n) ∈ carrier
  bar_mem : ∀ f ∈ carrier, (fun n => 1 - f n) ∈ carrier
  cap_mem : ∀ f ∈ carrier, ∀ g ∈ carrier, (fun n => max (f n) (g n)) ∈ carrier
  sign_mem : ∀ f ∈ carrier, (fun n => min (f n) 1) ∈ carrier
  detect_mem : ∀ f ∈ carrier, detect f ∈ carrier

abbrev Domain.Real (D : Domain) := ↥D.carrier
abbrev Domain.Functional (D : Domain) := D.Real → ℕ

namespace Domain

variable (D : Domain)

def scalar (n : ℕ) : D.Real := ⟨_, D.const_mem n⟩
def bar (f : D.Real) : D.Real := ⟨_, D.bar_mem _ f.property⟩
def cap (f g : D.Real) : D.Real := ⟨_, D.cap_mem _ f.property _ g.property⟩
def sign (f : D.Real) : D.Real := ⟨_, D.sign_mem _ f.property⟩
def scan (f : D.Real) : D.Real := ⟨_, D.detect_mem _ f.property⟩

structure FreeUF (U : D.Functional) : Prop where
  either : ∀ f, U f = 0 ∨ U (D.bar f) = 0
  upward : ∀ f g, U (D.cap f g) = 0 → U g = 0
  inter : ∀ f g, U f = 0 → U g = 0 → U (D.cap f g) = 0
  unbounded : ∀ f, U f = 0 → ∀ n, ∃ i > n, f.val i = 0
  normalize : ∀ f, U f = U (D.sign f)

def Searches (μ : D.Functional) : Prop :=
  ∀ f : D.Real, (∃ i, f.val i = 0) → f.val (μ f) = 0

/-- Exactly the instance of type-(1,0) choice needed for search. -/
def SearchChoice (T : Set D.Functional) : Prop :=
  ∀ U ∈ T, (∀ f : D.Real, ∃ n, U (D.scan f) = 0 → f.val n = 0) →
    ∃ μ ∈ T, ∀ f : D.Real, U (D.scan f) = 0 → f.val (μ f) = 0

theorem scan_iff {U : D.Functional}
    (he : ∀ f, U f = 0 ∨ U (D.bar f) = 0)
    (hu : ∀ f, U f = 0 → ∀ n, ∃ i > n, f.val i = 0)
    (f : D.Real) : U (D.scan f) = 0 ↔ ∃ i, f.val i = 0 := by
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := hu _ h 0
    obtain ⟨i, _, hi⟩ := (detect_zero f.val n).mp hn
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    rcases he (D.scan f) with h|h
    · exact h
    · obtain ⟨n, hn, hz⟩ := hu _ h i
      change 1 - detect f.val n = 0 at hz
      rw [(detect_zero _ _).mpr ⟨i, hn, hi⟩] at hz
      contradiction

theorem search_of_two_clauses {T : Set D.Functional} (choice : D.SearchChoice T)
    {U : D.Functional} (hU : U ∈ T)
    (he : ∀ f, U f = 0 ∨ U (D.bar f) = 0)
    (hu : ∀ f, U f = 0 → ∀ n, ∃ i > n, f.val i = 0) :
    ∃ μ ∈ T, D.Searches μ := by
  have h := D.scan_iff he hu
  have total (f : D.Real) : ∃ n, U (D.scan f) = 0 → f.val n = 0 := by
    by_cases hf : U (D.scan f) = 0
    · obtain ⟨n, hn⟩ := (h f).mp hf
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => (hf h').elim⟩
  obtain ⟨μ, hμ, g⟩ := choice U hU total
  exact ⟨μ, hμ, fun f hf => g f ((h f).mpr hf)⟩

theorem search {T : Set D.Functional} (choice : D.SearchChoice T)
    {U : D.Functional} (hU : U ∈ T) (h : D.FreeUF U) :
    ∃ μ ∈ T, D.Searches μ :=
  D.search_of_two_clauses choice hU h.either h.unbounded

/-- This is stronger than choice restricted to quantifier-free matrices. -/
def Choice (T : Set D.Functional) : Prop :=
  ∀ A : D.Real → ℕ → Prop, (∀ f, ∃ n, A f n) → ∃ F ∈ T, ∀ f, A f (F f)

theorem choice_full : D.Choice univ := by
  intro A h
  choose F hF using h
  exact ⟨F, mem_univ _, hF⟩

theorem choice_to_search {T : Set D.Functional} (h : D.Choice T) : D.SearchChoice T :=
  fun U _ => h (fun f n => U (D.scan f) = 0 → f.val n = 0)

end Domain

/-- Total recursive number functions, with their actual equality. -/
def recursiveReals : Domain where
  carrier := {f | Computable f}
  const_mem := Computable.const
  bar_mem := fun _ hf => Primrec.nat_sub.to_comp.comp (Computable.const 1) hf
  cap_mem := fun _ hf _ hg => Primrec.nat_max.to_comp.comp hf hg
  sign_mem := fun _ hf => Primrec.nat_min.to_comp.comp hf (Computable.const 1)
  detect_mem := by
    intro f hf
    change Computable f at hf
    exact Computable.nat_rec (h := fun _ p => min (f p.1) p.2)
      Computable.id (Computable.const 1)
      (Primrec.nat_min.to_comp.comp (hf.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).to₂

open Nat.Partrec Denumerable

/-- Every total recursive function has a number coding its graph. -/
theorem exists_index (f : recursiveReals.Real) :
    ∃ e : ℕ, ∀ n, f.val n ∈ Code.eval (ofNat Code e) n := by
  have hf : Computable f.val := f.property
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  refine ⟨Encodable.encode c, fun n => ?_⟩
  rw [ofNat_encode, hc]
  exact Part.mem_some _

/-- The functional is binary valued and looks only at the first argument
of its input. Its scalar section is a diagonal against all recursive reals. -/
theorem no_scalar_section :
    ∃ F : recursiveReals.Functional, (∀ f, F f ≤ 1) ∧
      ¬ ∃ g : recursiveReals.Real, ∀ n, g.val n = F (recursiveReals.scalar n) := by
  classical
  let d := fun n : ℕ => if 0 ∈ Code.eval (ofNat Code n) n then 1 else 0
  refine ⟨fun f => d (f.val 0), fun f => ?_, ?_⟩
  · dsimp [d]
    split <;> decide
  · rintro ⟨g, hg⟩
    obtain ⟨e, he⟩ := exists_index g
    have hd : d e ∈ Code.eval (ofNat Code e) e := by
      rw [← show g.val e = d e from hg e]
      exact he e
    dsimp [d] at hd
    split at hd
    · rename_i h
      exact Nat.one_ne_zero (Part.mem_unique hd h)
    · contradiction

end Idempotent_Ultrafilters.Higher
