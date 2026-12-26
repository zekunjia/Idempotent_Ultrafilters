module

public import Idempotent_Ultrafilters.Dense
public import Idempotent_Ultrafilters.Reduction

/-!
# Countable observations and Baire decisions

Separate an input-dependent vector of answers from the operation interpreting it.
The interpreter preserves the Baire property on pairs when each coordinate has it.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter Set
open scoped Classical

abbrev Input := Bits × Bits
abbrev Queries := ℕ → Set ℕ → Set ℕ

noncomputable def answers (U : Ultrafilter ℕ) (H : Queries) (x : Set ℕ) : Bits :=
  fun t => decide (H t x ∈ U)

def Regular (g : Bits → Prop) : Prop :=
  ∀ f : Input → Bits, (∀ i, BaireMeasurableSet {z | f z i = true}) →
    BaireMeasurableSet {z | g (f z)}

def Observed (U : Ultrafilter ℕ) (D : Set ℕ → Prop) : Prop :=
  ∃ (H : Queries) (g : Bits → Prop), (∀ i, Reads (H i)) ∧ Regular g ∧
    ∀ x, D x ↔ g (answers U H x)

theorem Observed.neg {U : Ultrafilter ℕ} {D : Set ℕ → Prop} (h : Observed U D) :
    Observed U (fun x => ¬ D x) := by
  obtain ⟨H,g,hH,hg,he⟩ := h
  exact ⟨H, fun b => ¬ g b, hH, fun f hf => (hg f hf).compl, fun x => not_congr (he x)⟩

theorem Observed.sup {U : Ultrafilter ℕ} {D : ℕ → Set ℕ → Prop}
    (h : ∀ i, Observed U (D i)) : Observed U (fun x => ∃ i, D i x) := by
  unfold Observed at h
  choose H g hH hg he using h
  let K : Queries := fun n => H n.unpair.1 n.unpair.2
  let part (i : ℕ) (b : Bits) : Bits := fun t => b (Nat.pair i t)
  refine ⟨K, fun b => ∃ i, g i (part i b), fun n => hH _ _, ?_, ?_⟩
  · intro f hf
    rw [show {z | ∃ i, g i (part i (f z))} = ⋃ i, {z | g i (part i (f z))} by ext; simp]
    exact BaireMeasurableSet.iUnion fun i => hg i (fun z => part i (f z)) fun j => hf _
  · intro x
    apply exists_congr
    intro i
    rw [he i]
    have eq : part i (answers U K x) = answers U (H i) x := by
      funext j
      simp [answers, part, K]
    rw [eq]

theorem observed_of_red {U : Ultrafilter ℕ} {r : ℕ} {D : Set ℕ → Prop}
    (hr : Red U r D) : Observed U D := by
  induction hr with
  | query F h =>
    refine ⟨fun _ => F, fun b => b 0 = true, fun _ => h, fun _ hf => hf 0, ?_⟩
    intro x
    simp [answers]
  | sup D _ ih => exact Observed.sup ih
  | inf D _ ih =>
    simpa only [not_exists, not_not] using
      (Observed.sup (D := fun i x => ¬ D i x) (fun i => (ih i).neg)).neg

/-- An arbitrary countable menu of Baire tests can be resolved by first success. -/
def Pieces {α : Type} (f : Input → α) : Prop :=
  ∀ t : Set α, BaireMeasurableSet (f ⁻¹' t)

theorem Pieces.const {α : Type} (a : α) : Pieces (fun _ => a) := by
  intro t
  by_cases h : a ∈ t
  · simpa [Set.preimage, h] using (isOpen_univ (X := Input)).baireMeasurableSet
  · simpa [Set.preimage, h] using (isOpen_empty (X := Input)).baireMeasurableSet

theorem Pieces.bind {α β : Type} [Countable α] {f : Input → α} (hf : Pieces f)
    {g : α → Input → β} (hg : ∀ i, Pieces (g i)) : Pieces (fun z => g (f z) z) := by
  intro t
  rw [show (fun z => g (f z) z) ⁻¹' t = ⋃ i, (f ⁻¹' {i}) ∩ (g i ⁻¹' t) by
    ext z; simp]
  exact BaireMeasurableSet.iUnion fun i => (hf _).inter (hg i _)

theorem select {α : Type} [Nonempty α] [Countable α] (P : Input → α → Prop)
    (hp : ∀ a, BaireMeasurableSet {z | P z a}) :
    ∃ f : Input → α, Pieces f ∧ ∀ z, (∃ a, P z a) → P z (f z) := by
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let p (z : Input) (n : ℕ) := P z (e n)
  let idx (z : Input) := if h : ∃ n, p z n then Nat.find h else 0
  have hidx : Pieces idx := by
    intro t
    let R (n : ℕ) := {z | p z n}
    have hr (n : ℕ) : BaireMeasurableSet (R n) := hp _
    have eq : idx ⁻¹' t = ((⋃ n, R n)ᶜ ∩ (fun _ : Input => 0) ⁻¹' t) ∪
        ⋃ n : t, R n.val ∩ (⋃ i : Fin n.val, R i.val)ᶜ := by
      ext z
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion,
        R, mem_ofPred_eq]
      by_cases h : ∃ n, p z n
      · simp only [idx, dite_eq_left h, h, not_true_eq_false, false_and, false_or]
        constructor
        · intro ht
          exact ⟨⟨Nat.find h, ht⟩, Nat.find_spec h, fun ⟨i,hi⟩ => Nat.find_min h i.isLt hi⟩
        · rintro ⟨n, hn, hm⟩
          have hle := Nat.find_min' h hn
          have hge : n.val ≤ Nat.find h := Nat.le_of_not_lt fun hlt =>
            hm ⟨⟨_, hlt⟩, Nat.find_spec h⟩
          rw [le_antisymm hle hge]
          exact n.property
      · simp only [idx, dite_eq_right h]
        exact ⟨fun h0 => .inl ⟨h,h0⟩, fun
          | .inl hh => hh.2
          | .inr ⟨i,hi,_⟩ => (h ⟨_,hi⟩).elim⟩
    rw [eq]
    exact ((BaireMeasurableSet.iUnion hr).compl.inter (Pieces.const 0 t)).union
      (BaireMeasurableSet.iUnion fun i => (hr i.val).inter
        (BaireMeasurableSet.iUnion fun j : Fin i.val => hr j.val).compl)
  refine ⟨fun z => e (idx z), fun s => hidx (e ⁻¹' s), ?_⟩
  rintro z ⟨a,ha⟩
  obtain ⟨n,rfl⟩ := he a
  have h : ∃ m, p z m := ⟨n, ha⟩
  simp only [idx, dite_eq_left h]
  exact Nat.find_spec h

end Idempotent_Ultrafilters.Rows
