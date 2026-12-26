module

public import Idempotent_Ultrafilters.NumericalSubstitution
public import Idempotent_Ultrafilters.NumericalPair

/-! # Representable tests on tuples of numerical inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed}

def Numeric (C : Frame indexed) (Γ : Ctx) (P : Args C Γ → Prop) :=
  ∃ f : Args C Γ → C.Num, Poly C Γ f ∧ ∀ e, f e = C.zero ↔ P e

namespace Numeric

variable {P Q : Args C Γ → Prop}

theorem congr (h : Numeric C Γ P) (i : ∀ e, P e ↔ Q e) : Numeric C Γ Q := by
  obtain ⟨f,d,r⟩ := h
  exact ⟨f,d,fun e => (r e).trans (i e)⟩

theorem pre (h : Numeric C Γ P) (r : Args C Δ → Args C Γ)
    (v : ∀ {t} (i : Var Γ t), Poly C Δ (fun e => coord C i (r e))) :
    Numeric C Δ fun e => P (r e) := by
  obtain ⟨f,d,s⟩ := h
  exact ⟨_,d.pre r v,fun e => s (r e)⟩

theorem wk (h : Numeric C Γ P) : Numeric C (τ::Γ) fun e => P e.1 := by
  obtain ⟨_,d,s⟩ := h
  exact ⟨_,d.wk,fun e => s e.1⟩

theorem zero {f : Args C Γ → C.Num} (d : Poly C Γ f) :
    Numeric C Γ fun e => f e = C.zero := ⟨_,d,fun _ => Iff.rfl⟩


private theorem paired (s : C.Num → Args C Γ) (a : Signal C Γ s) :
    Signal C (N::Γ) fun z =>
      (s (C.unary (Primrec.fst.comp Primrec.unpair) z),
         C.unary (Primrec.snd.comp Primrec.unpair) z) := by
  obtain ⟨f,e⟩ := C.identity
  intro t v
  cases v with
  | zero =>
    obtain ⟨g,d⟩ := C.pointwise (Primrec.snd.comp Primrec.unpair) f
    exact ⟨g,fun i => by simp only [d,e,id_eq,coord]⟩
  | succ v =>
    obtain ⟨r,b⟩ := a v
    obtain ⟨g,d⟩ := C.pointwise (Primrec.fst.comp Primrec.unpair) f
    obtain ⟨u,m⟩ := C.compose r g
    exact ⟨u,fun i => by simp only [m,b,d,e,id_eq,coord]⟩

theorem ex (hu : C.Projects) (P : Args C Γ → C.Num → Prop)
    (h : Numeric C (N::Γ) (fun e => P e.1 e.2)) :
    Numeric C Γ fun e => ∃ x, P e x := by
  classical
  obtain ⟨p,d,q⟩ := h
  refine ⟨fun e => if ∃ x, P e x then C.zero else C.succ C.zero,?_,fun e => ?_⟩
  · intro s a
    obtain ⟨f,e⟩ := d _ (paired s a)
    obtain ⟨g,t⟩ := hu.projection f
    obtain ⟨r,b⟩ := C.pointwise (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) g
    refine ⟨r,fun i => ?_⟩
    have eq (j) : C.read f (C.binary Primrec₂.natPair i j) = C.zero ↔ P (s i) j := by
      change C.read f (C.pair i j) = C.zero ↔ _
      rw [e]
      change p (s (C.left (C.pair i j)), C.right (C.pair i j)) = C.zero ↔ _
      rw [C.left_pair,C.right_pair]
      exact q (s i,j)
    have a : C.read g i = C.zero ↔ ∃ j, P (s i) j := (t i).trans (exists_congr eq)
    simp only [b]
    split
    · exact (C.min_one _).mpr (a.mpr ‹_›)
    · exact C.sign_positive _ (mt a.mp ‹_›)
  · simp [C.succ_ne_zero]

end Numeric

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
