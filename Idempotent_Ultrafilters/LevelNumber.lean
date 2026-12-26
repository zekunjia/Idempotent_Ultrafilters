module

public import Idempotent_Ultrafilters.LevelSyntax

/-! # Injective numerical codes for formulas -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.Form

open Bases

def number : Form → ℕ
  | .mem i j => cell 0 (cell i j)
  | .eq i j => cell 1 (cell i j)
  | .neg φ => cell 2 φ.number
  | .conj φ ψ => cell 3 (cell φ.number ψ.number)
  | .ex φ => cell 4 φ.number

private theorem cell_iff {i j k l : ℕ} : cell i j = cell k l ↔ i = k ∧ j = l :=
  ⟨cell_injective,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem number_injective : Function.Injective number := by
  intro φ
  induction φ with
  | mem i j => intro ψ; cases ψ <;> simp [number, cell_iff]
  | eq i j => intro ψ; cases ψ <;> simp [number, cell_iff]
  | neg φ ih => intro ψ; cases ψ <;> simp [number, cell_iff]; exact fun h => ih h
  | conj φ ψ ih jh =>
    intro θ
    cases θ <;> simp [number, cell_iff]
    exact fun h k => ⟨ih h, jh k⟩
  | ex φ ih => intro ψ; cases ψ <;> simp [number, cell_iff]; exact fun h => ih h

end Idempotent_Ultrafilters.Constructible.Form
