module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Logic.Equiv.List

/-!
# Extension of finite row decisions

Each row consists of a finite initial pattern and a constant tail.  The map
recording the tail bits sends every finite block of rows to a clopen cylinder.
A countable family of dense open conditions on the tail bits lets us refine
blocks while committing to an increasing list of output bits.
-/

@[expose] public section

open Filter List Topology

namespace Idempotent_Ultrafilters.Rows

abbrev Row := List Bool × Bool
abbrev Block := List Row
abbrev Bits := ℕ → Bool

/-- The prescribed row tails agree with a binary sequence. -/
def Fits (a : Block) (x : Bits) : Prop :=
  ∀ i : ℕ, ∀ h : i < a.length, (a[i]'h).2 = x i

/-- Every extension of the block admits a further extension on which the
first output bits agree with the prescribed list. -/
def DensePair (c : Block → ℕ → Bool) (a : Block) (s : List Bool) : Prop :=
  ∀ b : Block, a <+: b → ∃ t : Block, b <+: t ∧
    ∀ i : ℕ, ∀ h : i < s.length, s[i]'h = c t i

variable {c : Block → ℕ → Bool} {a b : Block} {s : List Bool} {x : Bits}

theorem dense_nil (c : Block → ℕ → Bool) : DensePair c [] [] :=
  fun b _ => ⟨b, prefix_refl b, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩

theorem DensePair.mono (h : DensePair c a s) (hab : a <+: b) : DensePair c b s :=
  fun t hbt => h t (hab.trans hbt)

theorem Fits.prefix (h : Fits b x) (hab : a <+: b) : Fits a x := by
  intro i hi
  rw [hab.getElem hi]
  exact h i _

theorem fits_nil (x : Bits) : Fits [] x :=
  fun i hi => False.elim (Nat.not_lt_zero i hi)

private theorem fits_of_agree {y : Bits} (hx : Fits a x)
    (h : ∀ i : ℕ, i < a.length → y i = x i) : Fits a y :=
  fun i hi => (hx i hi).trans (h i hi).symm

theorem fits_open (a : Block) : IsOpen {x | Fits a x} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨PiNat.cylinder x a.length, ?_, PiNat.isOpen_cylinder (fun _ => Bool) _ _,
      PiNat.self_mem_cylinder _ _⟩
  exact fun _ hy => fits_of_agree hx (PiNat.mem_cylinder_iff.mp hy)

theorem fits_closed (a : Block) : IsClosed {x | Fits a x} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨PiNat.cylinder x a.length, ?_, PiNat.isOpen_cylinder (fun _ => Bool) _ _,
      PiNat.self_mem_cylinder _ _⟩
  exact fun _ hy hf => hx (fits_of_agree hf fun i hi => (PiNat.mem_cylinder_iff.mp hy i hi).symm)

private theorem append_bit {t : Block} (h : ∀ i : ℕ, ∀ hi : i < s.length, s[i]'hi = c t i)
    {d : Bool} (hd : c t s.length = d) :
    ∀ i : ℕ, ∀ hi : i < (s ++ [d]).length, (s ++ [d])[i]'hi = c t i := by
  intro i hi
  by_cases his : i < s.length
  · rw [getElem_append_left his]
    exact h i his
  · have he : i = s.length := by simp only [length_append, length_cons, length_nil] at hi; omega
    subst i
    rw [getElem_append_right le_rfl]
    simpa using hd.symm

/-- Either the false branch stays dense, or some refinement only allows
true as the next bit whenever the old output prefix occurs. -/
theorem DensePair.next (h : DensePair c a s) :
    ∃ (b : Block) (d : Bool), a <+: b ∧ DensePair c b (s ++ [d]) := by
  by_cases hf : DensePair c a (s ++ [false])
  · exact ⟨a, false, prefix_refl a, hf⟩
  unfold DensePair at hf
  obtain ⟨b, hbad⟩ := not_forall.mp hf
  obtain ⟨hab, hdis⟩ := not_imp.mp hbad
  refine ⟨b, true, hab, ?_⟩
  intro v hbv
  obtain ⟨t, hvt, ht⟩ := h v (hab.trans hbv)
  refine ⟨t, hvt, append_bit ht ?_⟩
  cases hd : c t s.length
  · exact False.elim (hdis ⟨t, hbv.trans hvt, append_bit ht hd⟩)
  · rfl

private theorem fits_extend (h : Fits a x) (n : ℕ) :
    ∃ b : Block, a <+: b ∧ Fits b x ∧ n ≤ b.length := by
  let t : Block := List.ofFn fun i : Fin n => ([], x (a.length + i.val))
  refine ⟨a ++ t, prefix_append _ _, ?_, by simp [t]⟩
  intro i hi
  by_cases ha : i < a.length
  · rw [getElem_append_left ha]
    exact h i ha
  · have hle := Nat.le_of_not_lt ha
    rw [getElem_append_right hle]
    simp [t, Nat.add_sub_of_le hle]

theorem fits_exists (a : Block) : ∃ x : Bits, Fits a x := by
  refine ⟨fun i => if h : i < a.length then (a[i]'h).2 else false, ?_⟩
  intro i hi
  simp [hi]

private def choices (c : Block → ℕ → Bool) (a : Block) (s : List Bool) : Set Bits :=
  {x | ∃ (b : Block) (d : Bool), a <+: b ∧ Fits b x ∧ DensePair c b (s ++ [d])}

private theorem choices_open : IsOpen (choices c a s) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨b, d, hab, hx, hd⟩
  exact ⟨_, fun _ hy => ⟨b, d, hab, hy, hd⟩, fits_open b, hx⟩

private theorem choices_closure (h : DensePair c a s) (hx : Fits a x) :
    x ∈ closure (choices c a s) := by
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨_, ⟨z, n, rfl⟩, hxz, hzU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hxU hU
  obtain ⟨b, hab, hbx, hnb⟩ := fits_extend hx n
  obtain ⟨v, d, hbv, hv⟩ := (h.mono hab).next
  obtain ⟨y, hvy⟩ := fits_exists v
  refine ⟨y, hzU ?_, v, d, hab.trans hbv, hvy, hv⟩
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  have hib := hi.trans_le hnb
  exact ((hvy.prefix hbv i hib).symm.trans (hbx i hib)).trans
    (PiNat.mem_cylinder_iff.mp hxz i hi)

/-- On a single residual set of tail bits, every compatible dense pair
can be extended by one more decision, still compatible with those bits. -/
theorem generic (c : Block → ℕ → Bool) :
    ∃ O ∈ residual Bits, ∀ x ∈ O, ∀ (a : Block) (s : List Bool),
      DensePair c a s → Fits a x →
        ∃ (b : Block) (d : Bool), a <+: b ∧ Fits b x ∧ DensePair c b (s ++ [d]) := by
  let O : Set Bits := {x | ∀ (a : Block) (s : List Bool),
    DensePair c a s → Fits a x → x ∈ choices c a s}
  refine ⟨O, ?_, fun _ hx => hx⟩
  change ∀ᶠ x in residual Bits, ∀ (a : Block) (s : List Bool),
    DensePair c a s → Fits a x → x ∈ choices c a s
  refine eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun s => ?_
  have ho : IsOpen (choices c a s) := choices_open
  filter_upwards [eventuallyEqSet_iff.mp (closure_residualEq ho.isLocallyClosed)]
    with x hxc h hx
  exact hxc.mp (choices_closure h hx)

end Idempotent_Ultrafilters.Rows
