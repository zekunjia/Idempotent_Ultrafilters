module

public import Idempotent_Ultrafilters.PinnedPair

/-! # Coding the eventual agreements of a profile by a single real -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set
open Law (Tests Sample Realizes JointFinite)

def agreement (F : Tests) (s : Sample) : Set ℕ :=
  Bases.pack fun i => {m | F i s m = s.2 i}

def Supports (J : Mixed.Family) (M : Set V) (b : Bool) (A R : Set ℕ) :=
  ∀ Y ∈ reals M, Y.Infinite →
    (∀ i : ℕ, ∃ n : ℕ, ∀ m ∈ Y, n ≤ m → Bases.cell i m ∈ R) → SignedCylinder J A Y b

variable {M B : Set V} {F : Tests} {s t : Sample} {X Y : Set ℕ}

@[simp] theorem agreement_cell (F : Tests) (s : Sample) (i m : ℕ) :
    Bases.cell i m ∈ agreement F s ↔ F i s m = s.2 i := by
  change m ∈ Bases.row (agreement F s) i ↔ _
  rw [agreement,Bases.row_pack]
  rfl

theorem ProfileRows.agreement_mem (hs : ProfileRows M F s) (h : TransitiveZF M) :
    agreement F s ∈ reals M := by
  let row (i : ℕ) := {m | F i s m = s.2 i}
  have idm : Unary M (fun i => i) := fun a => a
  have e : Endomap M (fun x => real (row (num x))) := by
    intro k a ha
    exact realAbstraction h (fun v m => F (num (a v)) s m = s.2 (num (a v)))
      (hs.agrees_def h (ha.num h).lift ((first M k).num h))
  apply array_pack h (s := row)
  simpa only [num_nat] using Site.map_omega h (idm.graph_mem h)
    (F := fun x => real (row (num x))) e

theorem realization_agreement :
    Realizes F s Y ↔ Y.Infinite ∧
      ∀ i : ℕ, ∃ n : ℕ, ∀ m ∈ Y, n ≤ m → Bases.cell i m ∈ agreement F s := by
  simp only [Realizes,agreement_cell]

theorem Pinned.supports {J w q : Mixed.Family} {A : Set ℕ} {b : Bool}
    (p : Pinned M B J w q) (h : TransitiveZF B) (ha : A ∈ reals B)
    (e : A ∈ q ↔ b = true) (ls : ListsFilter F s w) :
    Supports J M b A (agreement F s) :=
  fun _ hy hi he => p.signed h ha hy (ls.pseudo (realization_agreement.mpr ⟨hi,he⟩)) e

theorem ProfileRows.joint (hs : ProfileRows M F s) (ht : ProfileRows M F t)
    (h : TransitiveZF M) (hx : X ∈ reals M) (e : JointFinite F X s t) :
    ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧ ∀ i : ℕ, ∃ n : ℕ, ∀ m ∈ Y, n ≤ m →
      Bases.cell i m ∈ agreement F s ∧ Bases.cell i m ∈ agreement F t := by
  obtain ⟨Y,hy,sub,es,et⟩ := hs.common ht h hx e
  refine ⟨Y,hy,sub,es.1,fun i => ?_⟩
  obtain ⟨a,h₁⟩ := (realization_agreement.mp es).2 i
  obtain ⟨b,h₂⟩ := (realization_agreement.mp et).2 i
  exact ⟨max a b,fun m hm hle => ⟨h₁ m hm (max_le_iff.mp hle).1,h₂ m hm (max_le_iff.mp hle).2⟩⟩

end Idempotent_Ultrafilters.Universe
