module

public import Idempotent_Ultrafilters.Slow
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Iterated cofinite limits on fixed arity tuples -/

@[expose] public section

namespace Idempotent_Ultrafilters

open Filter

namespace InnerFactor

/-- Coordinatewise cofinite quantifiers, in order from left to right. -/
def Cofinal : (r : ℕ) → ((Fin r → ℕ) → Prop) → Prop
  | 0, P => P Fin.elim0
  | r+1, P => ∀ᶠ i in (atTop : Filter ℕ), Cofinal r fun w => P (Fin.cons i w)

def tuple : (r : ℕ) → List ℕ → Fin r → ℕ
  | 0, _ => Fin.elim0
  | r+1, x => Fin.cons (x.headD 0) (tuple r x.tail)

theorem cofinal_iff (r : ℕ) (P : (Fin r → ℕ) → Prop) :
    Cofinal r P ↔ ∀ᶠ x in nestedTail r, P (tuple r x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Cofinal,nestedTail_cons]
    exact eventually_congr (Eventually.of_forall fun i => ih (fun w => P (Fin.cons i w)))

theorem cofinal_image (r : ℕ) {V : Ultrafilter ℕ} (f : Free V)
    (e : ∀ g : ℕ → ℕ, ¬ PPoint (V.map g)) :
    ∃ d : ℕ → (Fin r → ℕ), ∀ P, Cofinal r P → {m | P (d m)} ∈ V := by
  obtain ⟨c,h⟩ := nestedTail_image_of_no_image r f e
  exact ⟨tuple r ∘ c,fun P hp => h _ ((cofinal_iff r P).mp hp)⟩

end InnerFactor

end Idempotent_Ultrafilters
