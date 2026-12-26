module

public import Idempotent_Ultrafilters.LambdaNumeric
public import Idempotent_Ultrafilters.NumericalZeros

/-! # Numerical relations under connectives and quantification -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed}

namespace Numeric

variable {P Q : Args C Γ → Prop}

theorem neg (h : Numeric C Γ P) : Numeric C Γ fun v => ¬ P v := by
  obtain ⟨_,d,e⟩ := h
  exact ⟨_,d.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id),fun v =>
    (C.bar_zero _).trans (not_congr (e v))⟩

theorem and (h : Numeric C Γ P) (g : Numeric C Γ Q) :
    Numeric C Γ fun v => P v ∧ Q v := by
  obtain ⟨_,d,e⟩ := h
  obtain ⟨_,d',e'⟩ := g
  exact ⟨_,d.binary Primrec.nat_max d',fun v =>
    (C.max_zero _ _).trans (and_congr (e v) (e' v))⟩

theorem or (h : Numeric C Γ P) (g : Numeric C Γ Q) :
    Numeric C Γ fun v => P v ∨ Q v :=
  (h.neg.and g.neg).neg.congr fun _ => by tauto

theorem imp (h : Numeric C Γ P) (g : Numeric C Γ Q) :
    Numeric C Γ fun v => P v → Q v :=
  (h.and g.neg).neg.congr fun _ => by tauto

theorem iff (h : Numeric C Γ P) (g : Numeric C Γ Q) :
    Numeric C Γ fun v => P v ↔ Q v :=
  ((h.imp g).and (g.imp h)).congr fun _ => by tauto

theorem all (hu : C.Projects) (P : Args C Γ → C.Num → Prop)
    (h : Numeric C (N::Γ) (fun v => P v.1 v.2)) :
    Numeric C Γ fun v => ∀ x, P v x :=
  (ex hu (fun v n => ¬ P v n) h.neg).neg.congr fun _ => by simp

theorem eq {x y : Args C Γ → C.Num} (a : Poly C Γ x) (b : Poly C Γ y) :
    Numeric C Γ fun v => x v = y v :=
  ((zero (a.binary Primrec.nat_sub b)).and (zero (b.binary Primrec.nat_sub a))).congr
    fun _ => C.eq_zero _ _

end Numeric

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
