module

public import Idempotent_Ultrafilters.CategoryHierarchy

/-!
# Narrow hierarchies

At the leaves one may test a finite prefix or ask if the input itself
belongs to the ultrafilter. We distinguish allowing this query positively
from allowing either polarity. In both cases the defining family has two
finite-height sections, and the queried ultrafilter is the only free
ultrafilter that can be defined.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Cantor

variable {U V : Ultrafilter ℕ} {D : Family} {r : ℕ}

def Atom (U : Ultrafilter ℕ) (positive : Bool) (D : Family) : Prop :=
  FiniteTest D ∨ D = large U ∨ (positive = false ∧ D = (large U)ᶜ)

def Positive (U : Ultrafilter ℕ) : Set Family := {D | FiniteHeight (Atom U true) D}
def Narrow (U : Ultrafilter ℕ) : Set Family := {D | FiniteHeight (Atom U false) D}
def Broad (U : Ultrafilter ℕ) : Set Family := {D | ∃ r, Red U r (· ∈ D)}

theorem arithmetic_atom {p : Bool} (h : Arithmetic D) : FiniteHeight (Atom U p) D := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.relax fun _ h' => .inl h'⟩

theorem large_atom {p : Bool} : FiniteHeight (Atom U p) (large U) :=
  ⟨0, .base (.inr (.inl rfl))⟩

theorem compl_large_atom : FiniteHeight (Atom U false) (large U)ᶜ :=
  ⟨0, .base (.inr (.inr ⟨rfl, rfl⟩))⟩

/-- Fixing the oracle answer does not increase the depth. -/
theorem Layer.sections {p : Bool} (h : Layer (Atom U p) r D) :
    ∃ L H : Family, Layer FiniteTest r L ∧ Layer FiniteTest r H ∧
      (p = true → L ⊆ H) ∧
      (∀ x ∉ U, x ∈ D ↔ x ∈ L) ∧ (∀ x ∈ U, x ∈ D ↔ x ∈ H) := by
  have top : Layer FiniteTest 0 univ := .base ⟨0, fun _ _ _ => iff_of_true trivial trivial⟩
  have bot : Layer FiniteTest 0 ∅ := .base ⟨0, fun _ _ _ => iff_of_false id id⟩
  induction h with
  | @base D h =>
    rcases h with ht | rfl | ⟨rfl, rfl⟩
    · exact ⟨D, D, .base ht, .base ht, fun _ => Subset.rfl,
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    · exact ⟨∅, univ, bot, top, fun _ => empty_subset _,
        fun _ hx => iff_of_false hx id, fun _ hx => iff_of_true hx trivial⟩
    · exact ⟨univ, ∅, top, bot, by simp,
        fun _ hx => iff_of_true hx trivial, fun _ hx => iff_of_false (not_not.mpr hx) id⟩
  | @sup _ D _ ih =>
    choose L H hL hH hsub h₀ h₁ using ih
    refine ⟨{x | ∃ i, x ∈ L i}, {x | ∃ i, x ∈ H i}, .sup hL, .sup hH, ?_, ?_, ?_⟩
    · rintro hp x ⟨i, hi⟩
      exact ⟨i, hsub i hp hi⟩
    · exact fun x hx => exists_congr fun i => h₀ i x hx
    · exact fun x hx => exists_congr fun i => h₁ i x hx
  | @inf _ D _ ih =>
    choose L H hL hH hsub h₀ h₁ using ih
    refine ⟨{x | ∀ i, x ∈ L i}, {x | ∀ i, x ∈ H i}, .inf hL, .inf hH, ?_, ?_, ?_⟩
    · exact fun hp _ hx i => hsub i hp (hx i)
    · exact fun x hx => forall_congr' fun i => h₀ i x hx
    · exact fun x hx => forall_congr' fun i => h₁ i x hx

theorem positive_sections : D ∈ Positive U ↔
    ∃ L H : Family, Arithmetic L ∧ Arithmetic H ∧ L ⊆ H ∧ D = L ∪ (large U ∩ H) := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨L, H, hl, hh, sub, h₀, h₁⟩ := h.sections
    refine ⟨L, H, ⟨r, hl⟩, ⟨r, hh⟩, sub rfl, ?_⟩
    ext x
    by_cases hx : x ∈ U
    · rw [h₁ x hx]
      exact ⟨fun hi => .inr ⟨hx, hi⟩, fun h => h.elim (fun h' => sub rfl h') And.right⟩
    · rw [h₀ x hx]
      exact ⟨Or.inl, fun h => h.elim id fun h' => (hx h'.1).elim⟩
  · rintro ⟨L, H, hl, hh, _, rfl⟩
    exact (arithmetic_atom hl).union (large_atom.inter (arithmetic_atom hh))

theorem narrow_sections : D ∈ Narrow U ↔
    ∃ L H : Family, Arithmetic L ∧ Arithmetic H ∧
      D = (large U ∩ H) ∪ ((large U)ᶜ ∩ L) := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨L, H, hl, hh, _, h₀, h₁⟩ := h.sections
    refine ⟨L, H, ⟨r, hl⟩, ⟨r, hh⟩, ?_⟩
    ext x
    by_cases hx : x ∈ U
    · simp [large, hx, h₁ x hx]
    · simp [large, hx, h₀ x hx]
  · rintro ⟨L, H, hl, hh, rfl⟩
    exact (large_atom.inter (arithmetic_atom hh)).union
      (compl_large_atom.inter (arithmetic_atom hl))

theorem positive_to_narrow (U : Ultrafilter ℕ) : Positive U ⊆ Narrow U := by
  rintro _ ⟨r, h⟩
  refine ⟨r, h.relax ?_⟩
  rintro D (hd | hd | ⟨h, _⟩)
  · exact .inl hd
  · exact .inr (.inl hd)
  · contradiction

theorem narrow_iff_eq (hf : Free V) : large V ∈ Narrow U ↔ V = U := by
  constructor
  · intro h
    obtain ⟨L, H, hl, hh, e⟩ := narrow_sections.mp h
    apply rigid hf (U := U) hl.baire hh.baire
    exact congrArg (fun D => bits ⁻¹' D) e
  · rintro rfl
    exact large_atom

theorem positive_iff_eq (hf : Free V) : large V ∈ Positive U ↔ V = U := by
  constructor
  · exact fun h => (narrow_iff_eq hf).mp (positive_to_narrow _ h)
  · rintro rfl
    exact large_atom

theorem narrow_idempotent (hf : Free U) :
    (∃ V : Ultrafilter ℕ, Free V ∧ Idempotent V ∧ large V ∈ Narrow U) ↔ Idempotent U := by
  constructor
  · rintro ⟨V, hv, hi, h⟩
    rwa [← (narrow_iff_eq hv).mp h]
  · exact fun hi => ⟨U, hf, hi, large_atom⟩

theorem FiniteTest.query (ht : FiniteTest D) (U : Ultrafilter ℕ) : Red U 0 (· ∈ D) := by
  obtain ⟨k, hk⟩ := ht
  let F := fun x : Set ℕ => {_n : ℕ | x ∈ D}
  have hF : Reads F := fun _ => ⟨k, hk⟩
  have e : D = {x | F x ∈ U} := by
    ext x
    by_cases hx : x ∈ D <;> simp [F, hx]
    exact Filter.univ_mem
  rw [e]
  exact Red.query F hF

theorem Atom.query {p : Bool} (ha : Atom U p D) : Red U 0 (· ∈ D) := by
  rcases ha with h | rfl | ⟨_, rfl⟩
  · exact h.query _
  · exact .query id fun n => ⟨n + 1, fun _ _ h => h n (Nat.lt_succ_self n)⟩
  · have e : (large U)ᶜ = {x : Set ℕ | xᶜ ∈ U} := by
      ext x
      exact Ultrafilter.compl_mem_iff_notMem.symm
    rw [e]
    exact .query (fun x => xᶜ) fun n =>
      ⟨n + 1, fun _ _ h => not_congr (h n (Nat.lt_succ_self n))⟩

theorem Layer.to_red {p : Bool} (h : Layer (Atom U p) r D) : Red U r (· ∈ D) := by
  induction h with
  | base h => exact h.query
  | @sup _ F _ ih => exact .sup (fun i x => x ∈ F i) ih
  | @inf _ F _ ih => exact .inf (fun i x => x ∈ F i) ih

theorem narrow_to_broad (U : Ultrafilter ℕ) : Narrow U ⊆ Broad U := by
  rintro _ ⟨r, h⟩
  exact ⟨r, h.to_red⟩

theorem compl_not_positive (hf : Free U) : (large U)ᶜ ∉ Positive U := by
  intro h
  obtain ⟨L, H, hl, _, _, e⟩ := positive_sections.mp h
  have alt : (large U)ᶜ = L := by
    apply Subset.antisymm
    · intro x hx
      have hy := e ▸ hx
      exact (show x ∈ L ∪ (large U ∩ H) from hy).elim id fun h => (hx h.1).elim
    · rw [e]
      exact subset_union_left
  apply not_baire hf
  apply BaireMeasurableSet.of_compl
  rw [← alt] at hl
  exact hl.baire

/-- The successor shift changes the parities, so it never fixes an ultrafilter.
The inverse image of a family along this coordinate shift has a depth-zero query. -/
theorem successor_image (hf : Free U) :
    let V := U.map Nat.succ
    Free V ∧ Red U 0 (fun x => x ∈ V) ∧ V ≠ U ∧ large V ∉ Narrow U := by
  let V := U.map Nat.succ
  have hv : Free V := by
    intro n hn
    have h' : {i | Nat.succ i = n} ∈ U := hn
    obtain ⟨i, hi, hi'⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h' (hf.tail n))
    exact (Nat.lt_succ_self i).not_ge ((show Nat.succ i = n from hi).le.trans hi')
  suffices ne : V ≠ U from
    ⟨hv, .query (fun x => Nat.succ ⁻¹' x)
      (fun n => ⟨n + 2, fun _ _ h => h (n+1) (Nat.lt_succ_self _)⟩),
      ne, fun h => ne ((narrow_iff_eq hv).mp h)⟩
  intro e
  let A : Set ℕ := {i | i % 2 = 0}
  have ea : Nat.succ ⁻¹' A = Aᶜ := by
    ext i
    change (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0
    omega
  have impossible : A ∈ U ↔ A ∉ U := calc
    A ∈ U ↔ A ∈ V := by rw [e]
    _ ↔ Nat.succ ⁻¹' A ∈ U := Iff.rfl
    _ ↔ A ∉ U := by rw [ea, Ultrafilter.compl_mem_iff_notMem]
  exact iff_not_self impossible

theorem shift_witness (hf : Free U) :
    ∃ V : Ultrafilter ℕ, Free V ∧ Red U 0 (fun x => x ∈ V) ∧ large V ∉ Narrow U := by
  obtain ⟨hv, hr, _, hn⟩ := successor_image hf
  exact ⟨U.map Nat.succ, hv, hr, hn⟩

theorem strict_hierarchy (hf : Free U) : Positive U ⊂ Narrow U ∧ Narrow U ⊂ Broad U := by
  obtain ⟨V, _, hv, hn⟩ := shift_witness hf
  exact ⟨⟨positive_to_narrow U, fun h => compl_not_positive hf (h compl_large_atom)⟩,
    ⟨narrow_to_broad U, fun h => hn (h ⟨0, hv⟩)⟩⟩

end Idempotent_Ultrafilters.Cantor
