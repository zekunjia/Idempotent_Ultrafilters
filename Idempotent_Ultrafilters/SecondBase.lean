module

public import Idempotent_Ultrafilters.SecondBaseSyntax
public import Idempotent_Ultrafilters.SecondInstances

/-! # Equivalence of the numerical matrix rules with the object-language schemes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.System

def SatisfiesBase (S : System) : Prop :=
  ∀ {p}, Scheme.Axiom p → ∀ (v : List S.Num) (w : List (Set S.Num)),
    (∀ X ∈ w, X ∈ S.sets) → p.holds S v w

theorem term_expr (S : System) (v : List S.Num) (t : Term) :
    S.Expr fun i j => t.eval S (j::i::v) := by
  induction t with
  | var n =>
    match n with
    | 0 => exact .second
    | 1 => exact .first
    | k+2 => exact .param (v[k]?.getD S.zero)
  | zero => exact .param S.zero
  | succ _ ih => exact .next ih
  | un h _ ih => exact .unary h ih
  | bin h _ _ ih jh => exact .binary h ih jh

variable {S : System}

theorem Base.matrix (h : S.Base) {p : Form} (m : Second.Matrix p)
    (v : List S.Num) (w : List (Set S.Num)) (hw : ∀ X ∈ w, X ∈ S.sets) :
    S.Matrix fun i j => p.holds S (j::i::v) w := by
  induction m with
  | eq s t => exact .eq (S.term_expr v s) (S.term_expr v t)
  | mem t k =>
    have ok : w[k]?.getD ∅ ∈ S.sets := by
      by_cases hk : k < w.length
      · rw [List.getElem?_eq_getElem hk, Option.getD_some]
        exact hw _ (List.getElem_mem hk)
      · rw [List.getElem?_eq_none (le_of_not_gt hk), Option.getD_none]
        exact h.empty
    exact .mem (S.term_expr v t) ok
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh

private theorem holds_nonzero (S : System) (v : List S.Num) (w : List (Set S.Num)) :
    Scheme.nonzero.holds S v w ↔ ∀ a, S.succ a ≠ S.zero := by
  rw [Scheme.nonzero,Form.holds_all]
  rfl

theorem Base.satisfies (h : S.Base) : S.SatisfiesBase := by
  intro p ax v w hw
  cases ax with
  | succ => exact (holds_nonzero S v w).mpr h.nonzero
  | ind m =>
    apply (Scheme.holds_induction S v w m).mpr
    exact fun both => h.induction (h.matrix m v w hw) both.1 both.2
  | comp m n =>
    apply (Scheme.holds_delta S v w m).mpr
    intro e
    exact ⟨_,h.delta (h.matrix m v w hw) (h.matrix n v w hw) e,fun _ => Iff.rfl⟩

theorem SatisfiesBase.base (h : S.SatisfiesBase) : S.Base := by
  constructor
  · exact (holds_nonzero S [] []).mp (h .succ [] [] (by simp))
  · intro P m b s
    obtain ⟨v,w,hw,f⟩ := m.reify
    obtain ⟨p,a,e⟩ := f v w (List.Subset.refl _) (List.Subset.refl _)
    have hi := (Scheme.holds_induction S v w a).mp (h (.ind a) v w hw)
    simp only [e] at hi
    exact hi ⟨b,s⟩
  · intro P Q m n d
    obtain ⟨v,w,hw,f⟩ := m.reify.combine n.reify
    obtain ⟨p,q,a,b,e,g⟩ := f v w (List.Subset.refl _) (List.Subset.refl _)
    have hd := (Scheme.holds_delta (q := q) S v w a).mp (h (.comp a b) v w hw)
    simp only [e,g] at hd
    obtain ⟨X,hX,hits⟩ := hd d
    exact (show X = {i | ∃ w, P i w} from Set.ext hits) ▸ hX

theorem base_iff (S : System) : S.Base ↔ S.SatisfiesBase :=
  ⟨Base.satisfies,SatisfiesBase.base⟩

end Idempotent_Ultrafilters.Higher.Second.System
