module

public import Idempotent_Ultrafilters.LawLiteralTree

/-! # Shape tables for literal countable trees -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External

open ForcingName Set Words
open scoped Classical

/-- Follow a reversed path, retaining missing slots as missing. -/
def follow (t : Law.Term) : List ℕ → Option Law.Term
  | [] => some t
  | n :: l => (follow t l).bind (fun s => s.child n)

variable (t : Law.Term)

def entry (i : ℕ) := follow t (Encoding.path i)

theorem entry_root : entry t 0 = some t := rfl

theorem entry_next {i : ℕ} {s : Law.Term} (h : entry t i = some s) (n : ℕ) :
    entry t (Encoding.extend i n) = s.child n := by
  rw [entry,Encoding.path_extend,follow,← entry,h]
  rfl

def shapeMatrix (i : ℕ) : ℕ → ℕ
  | 0 => if (entry t i).isSome then 3 else 0
  | n+1 => Encoding.extend i n

theorem shape_op (i : ℕ) :
    opcode (code (shapeMatrix t)) i = if (entry t i).isSome then 3 else 0 := by
  simp [opcode,code,shapeMatrix]

theorem shape_port (i n : ℕ) :
    port (code (shapeMatrix t)) i n = Encoding.extend i n := by
  simp [port,code,shapeMatrix]

theorem shape_founded : WellFounded (edge (code (shapeMatrix t))) := by
  have absent {i} (a : entry t i = none) : Acc (edge (code (shapeMatrix t))) i := by
    refine .intro _ fun _ h => ?_
    have b := h.1
    simp [shape_op,a] at b
  have present (s : Law.Term) : ∀ i, entry t i = some s → Acc (edge (code (shapeMatrix t))) i := by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro i a
      refine .intro _ ?_
      rintro _ ⟨_,n,rfl⟩
      rw [shape_port]
      have h := entry_next t a n
      cases e : s.child n with
      | none => exact absent (h.trans e)
      | some u => exact ih u (Law.Term.child_lt e) _ (h.trans e)
  constructor
  intro i
  cases a : entry t i with
  | none => exact absent a
  | some s => exact present s _ a

noncomputable def shapeTable : Program (univ : Set V) where
  matrix := shapeMatrix t
  inside := mem_univ _
  founded := shape_founded t
  root := by simp [shape_op,entry_root]

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.External
