module

public import Idempotent_Ultrafilters.LambdaProof

/-! # Soundness in the arithmetic spaces -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Arith

variable {rules : ArithmeticRules}

variable {Γ : Ctx} {t : Ty}

theorem Proof.widen {full : Bool} {H : List (Form Γ)} {p : Form Γ} (d : Proof full H p rules) :
    Derives H p := by
  induction d with
  | hyp h => exact .hyp h
  | intro _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | classical _ ih => exact .classical ih
  | conj _ _ ih jh => exact .conj ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | gen _ ih => exact .gen ih
  | spec x _ ih => exact .spec x ih
  | witness x _ ih => exact .witness x ih
  | obtain _ _ ih jh => exact .obtain ih jh
  | refl x => exact .refl x
  | replace p _ _ ih jh => exact .replace p ih jh
  | defining he => exact .defining he.allow
  | nonzero x => exact .nonzero x
  | injective x y => exact .injective x y
  | induction p _ _ _ ih jh => exact .induction p (.inl rfl) ih jh
  | ac p hp _ => exact .ac p hp (.inl rfl)

def Models (e : ctx Γ) (H : List (Form Γ)) := ∀ p ∈ H, p.holds e

theorem Models.cons {H : List (Form Γ)} {e : ctx Γ} {p : Form Γ}
    (h : Models e H) (hp : p.holds e) : Models e (p::H) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact h q hq

theorem Models.up {H : List (Form Γ)} {e : ctx Γ} (h : Models e H) (x : t.den) :
    Models (Γ := t :: Γ) (e,x) (up H t) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact (p.holds_wk e x).mpr (h p hp)

theorem Proof.sound {full : Bool} {H : List (Form Γ)} {p : Form Γ} (d : Proof full H p rules)
    (e : ctx Γ) (h : Models e H) : p.holds e := by
  induction d with
  | hyp hp => exact h _ hp
  | intro _ ih => exact fun hp => ih e (h.cons hp)
  | mp _ _ ih jh => exact ih e h (jh e h)
  | classical _ ih => exact Classical.byContradiction fun hp => ih e (h.cons hp)
  | conj _ _ ih jh => exact ⟨ih e h,jh e h⟩
  | left _ ih => exact (ih e h).1
  | right _ ih => exact (ih e h).2
  | gen _ ih => exact fun x => ih _ (h.up x)
  | spec x _ ih => exact (Form.holds_inst _ _ _).mpr (ih e h (x.interp e))
  | witness x _ ih => exact ⟨x.interp e,(Form.holds_inst _ _ _).mp (ih e h)⟩
  | obtain _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih e h
    exact (Form.holds_wk _ e x).mp (jh _ ((h.up x).cons hx))
  | refl => exact (holds_equal _ _ _ _).mpr rfl
  | replace p _ _ ih jh =>
    rw [Form.holds_inst,← ((holds_equal _ _ _ _).mp (ih e h))]
    exact (Form.holds_inst _ _ _).mp (jh e h)
  | defining he => exact (holds_equal _ _ _ _).mpr (he.sound e)
  | nonzero x => exact Nat.succ_ne_zero (x.interp e)
  | injective x y => exact @Nat.succ.inj (x.interp e) (y.interp e)
  | induction p _ _ _ ih jh =>
    intro n
    change ℕ at n
    induction n with
    | zero => exact (p.holds_inst _ _).mp (ih e h)
    | succ n g => exact (advance_iff p e n).mp (jh _ ((h.up (t := N) n).cons g))
  | ac p hp _ => exact choice_valid hp e

theorem sound {full : Bool} {p : Form []} (h : Proof full [] p rules) : p.holds () :=
  h.sound () (fun _ hp => (List.not_mem_nil hp).elim)

end Idempotent_Ultrafilters.Higher.Lambda
