module

public import Idempotent_Ultrafilters.JumpValues

/-! # Primitive recursive tabulation with an arbitrary result type -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

variable {α : Type} (op : ℕ → ℕ → List α → α)

/-- The first argument is fixed; the table contains the entries strictly
before the second argument. -/
def history (s : ℕ) : ℕ → List α :=
  Nat.rec [] (fun n v => v ++ [op s n v])

def course (s n : ℕ) : α := op s n (history op s n)

theorem history_eq (s n : ℕ) : history op s n = (List.range n).map (course op s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change history op s n ++ [course op s n] = _
    rw [ih, List.range_succ, List.map_append]
    rfl

theorem history_get [Inhabited α] (s : ℕ) {i n : ℕ} (h : i < n) :
    (history op s n).getI i = course op s i := by
  rw [history_eq, List.getI_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa)]
  simp

theorem course_pr [Primcodable α] {op : ℕ → ℕ → List α → α}
    (h : Primrec (fun z : ℕ × ℕ × List α => op z.1 z.2.1 z.2.2)) : Primrec₂ (course op) := by
  refine Primrec.nat_strong_rec _ (g := fun s xs => some (op s xs.length xs))
    (Primrec.option_some.comp (h.comp (Primrec.fst.pair
      ((Primrec.list_length.comp Primrec.snd).pair Primrec.snd)))).to₂ ?_
  intro s n
  simp only [List.length_map, List.length_range]
  rw [← history_eq]
  rfl

end Idempotent_Ultrafilters.Higher.Internal.SatLang
