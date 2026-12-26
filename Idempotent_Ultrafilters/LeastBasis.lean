module

public import Idempotent_Ultrafilters.BasisCode

/-!
# Least-basis recursion and countable records

The order on subsets of the natural numbers is used twice, for the stages
and for choosing the least eligible code. A record consists of two sets of
numbers, listing stages and the corresponding choices in matching rows.
The list need not be injective and does not need to be in increasing order.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Bases

open Set Filter

abbrev OrderRel := Set ℕ → Set ℕ → Prop

/-- A strict well-order whose proper initial segments are countable. -/
structure Short (R : OrderRel) : Prop where
  wf : WellFounded R
  trich : ∀ A B, R A B ∨ A = B ∨ R B A
  trans : ∀ {A B C}, R A B → R B C → R A C
  small : ∀ A, {X | R X A}.Countable

variable {R : OrderRel}

def Eligible (R : OrderRel) (x : Set ℕ → Set ℕ) (A S : Set ℕ) : Prop :=
  Basis S ∧ Decides S A ∧ ∀ X, R X A → Below S (x X)

def Canonical (R : OrderRel) (x : Set ℕ → Set ℕ) : Prop :=
  ∀ A, Eligible R x A (x A) ∧ ∀ S, Eligible R x A S → ¬ R S (x A)

private theorem directed_of_chain (h : Short R) (x : Set ℕ → Set ℕ)
    (hr : ∀ X Y, R X Y → Below (x Y) (x X)) (X Y : Set ℕ) :
    ∃ Z, Below (x Z) (x X) ∧ Below (x Z) (x Y) := by
  rcases h.trich X Y with hl | rfl | hg
  · exact ⟨Y, hr X Y hl, .refl _⟩
  · exact ⟨X, .refl _, .refl _⟩
  · exact ⟨X, .refl _, hr Y X hg⟩

/-- The stage of the recursion really is the least eligible code, not just
an arbitrary witness of the stage condition. -/
theorem Short.canonical (h : Short R) : ∃ x, Canonical R x := by
  classical
  let P (A : Set ℕ) (g : ∀ X, R X A → Set ℕ) (S : Set ℕ) :=
    Basis S ∧ Decides S A ∧ ∀ X (e : R X A), Below S (g X e)
  let step (A : Set ℕ) (g : ∀ X, R X A → Set ℕ) :=
    if e : {S | P A g S}.Nonempty then
      Classical.choose (h.wf.has_min {S | P A g S} e)
    else ∅
  let x := h.wf.fix (C := fun _ => Set ℕ) step
  refine ⟨x, ?_⟩
  intro A
  induction A using h.wf.induction with
  | h A ih =>
    let I := {X | R X A}
    let _ : Countable I := h.small A
    let f := fun X : I => x X.val
    have hb (X : I) : Basis (f X) := (ih X.val X.property).1.1
    have hd (X Y : I) : ∃ Z, Below (f Z) (f X) ∧ Below (f Z) (f Y) := by
      rcases h.trich X.val Y.val with hl | he | hg
      · exact ⟨Y, (ih Y.val Y.property).1.2.2 X.val hl, .refl _⟩
      · cases Subtype.ext he
        exact ⟨X, .refl _, .refl _⟩
      · exact ⟨X, .refl _, (ih X.val X.property).1.2.2 Y.val hg⟩
    obtain ⟨S, hs, ha, ht⟩ := extend hb hd A
    have hex : {S | P A (fun X _ => x X) S}.Nonempty :=
      ⟨S, hs, ha, fun X e => ht ⟨X, e⟩⟩
    have eq : x A = step A (fun X _ => x X) := h.wf.fix_eq step A
    rw [eq]
    unfold step
    rw [dite_eq_left hex]
    exact Classical.choose_spec (h.wf.has_min _ hex)

/-- The two row codes describe a graph, potentially with repetitions. -/
def Entry (d t X S : Set ℕ) : Prop := ∃ i, row d i = X ∧ row t i = S

def Covers (R : OrderRel) (d t A : Set ℕ) : Prop :=
  ∀ X, (R X A ∨ X = A) ↔ ∃ S, Entry d t X S

def Checks (R : OrderRel) (d t X S : Set ℕ) : Prop :=
  Basis S ∧ Decides S X ∧
    ∀ Y T, Entry d t Y T → R Y X → Below S T

def Record (R : OrderRel) (d t A : Set ℕ) : Prop :=
  Covers R d t A ∧ ∀ X S, Entry d t X S →
    Checks R d t X S ∧ ∀ T, Checks R d t X T → ¬ R T S

/-- The input is accepted when the last decision of a correct record is positive. -/
def Accepted (R : OrderRel) (A : Set ℕ) : Prop :=
  ∃ d t, Record R d t A ∧ ∃ S, Entry d t A S ∧ Positive S A

variable {x : Set ℕ → Set ℕ} {A d t : Set ℕ}

private theorem check_iff (h : Short R) (hc : Covers R d t A)
    {X : Set ℕ} (hx : R X A ∨ X = A)
    (ha : ∀ Y, R Y X → ∀ T, Entry d t Y T → T = x Y) (S : Set ℕ) :
    Checks R d t X S ↔ Eligible R x X S := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro H Y hy
    have hya : R Y A := hx.elim (h.trans hy) fun e => e ▸ hy
    obtain ⟨T, ht⟩ := (hc Y).mp (Or.inl hya)
    rw [← ha Y hy T ht]
    exact H Y T ht hy
  · intro H Y T ht hy
    rw [ha Y hy T ht]
    exact H Y hy

/-- Every entry, including every repeat of a stage, agrees with the true
recursion, since all earlier stages occur and comparisons range over all codes. -/
theorem Record.agrees (hr : Record R d t A) (h : Short R) (hx : Canonical R x)
    (X : Set ℕ) : ∀ S, Entry d t X S → S = x X := by
  induction X using h.wf.induction with
  | h X ih =>
    intro S hs
    have he := check_iff h hr.1 ((hr.1 X).mpr ⟨S, hs⟩) ih
    obtain ⟨hc, hm⟩ := hr.2 X S hs
    rcases h.trich S (x X) with hl | e | hg
    · exact ((hx X).2 S ((he S).mp hc) hl).elim
    · exact e
    · exact (hm (x X) ((he _).mpr (hx X).1) hg).elim

theorem Canonical.record (hx : Canonical R x) (h : Short R) (A : Set ℕ) :
    ∃ d t, Record R d t A := by
  obtain ⟨f, hf⟩ := ((h.small A).insert A).exists_eq_range (insert_nonempty _ _)
  let d := pack f
  let t := pack (x ∘ f)
  have he (X S : Set ℕ) : Entry d t X S → S = x X := by
    rintro ⟨i, rfl, rfl⟩
    simp [d, t]
  have hc : Covers R d t A := by
    intro X
    constructor
    · intro ha
      have hm : X ∈ range f := by
        rw [← hf]
        exact ha.elim Or.inr Or.inl
      obtain ⟨i, rfl⟩ := hm
      exact ⟨x (f i), i, by rw [show d = pack f from rfl, row_pack], by simp [t]⟩
    · rintro ⟨S, i, hi, _⟩
      have hm : f i ∈ insert A {Y | R Y A} := hf.symm ▸ mem_range_self i
      rw [← hi]
      simp only [d, row_pack]
      exact Or.symm hm
  refine ⟨d, t, hc, ?_⟩
  intro X S hs
  have hh := check_iff h hc ((hc X).mpr ⟨S, hs⟩) (fun Y _ => he Y)
  rw [he X S hs]
  exact ⟨(hh _).mpr (hx X).1, fun T ht => (hx X).2 T ((hh T).mp ht)⟩

theorem Canonical.accepted_iff (hx : Canonical R x) (h : Short R) (A : Set ℕ) :
    Accepted R A ↔ Positive (x A) A := by
  constructor
  · rintro ⟨d, t, hr, S, hs, hp⟩
    rwa [← hr.agrees h hx A S hs]
  · intro hp
    obtain ⟨d, t, hr⟩ := hx.record h A
    obtain ⟨S, hs⟩ := (hr.1 A).mp (Or.inr rfl)
    exact ⟨d, t, hr, S, hs, (hr.agrees h hx A S hs).symm ▸ hp⟩

/-- This membership test uses only the order, natural arithmetic and coded
subsets of the natural numbers. The entire tower is not a parameter. -/
theorem Short.idempotent (h : Short R) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ ∀ A : Set ℕ, A ∈ U ↔ Accepted R A := by
  obtain ⟨x, hx⟩ := h.canonical
  have hr : ∀ X Y, R X Y → Below (x Y) (x X) := fun X Y => (hx Y).1.2.2 X
  obtain ⟨U, hf, hi, hu⟩ :=
    common_basis (fun X => (hx X).1.1) (directed_of_chain h x hr)
  refine ⟨U, hf, hi, ?_⟩
  intro A
  rw [hx.accepted_iff h]
  constructor
  · intro hm
    exact (hx A).1.2.1.resolve_right fun hn =>
      Ultrafilter.compl_mem_iff_notMem.mp
        (mem_of_superset (hu A 0) (show row (x A) 0 ⊆ Aᶜ from fun _ => hn _)) hm
  · exact fun hp => mem_of_superset (hu A 0) (fun _ => hp _)

end Idempotent_Ultrafilters.Bases
