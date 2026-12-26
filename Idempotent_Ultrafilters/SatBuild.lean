module

public import Idempotent_Ultrafilters.SatClauses

/-! # Building a first-order formula around an arbitrary internal predicate code -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed} {A : C.Num → Prop} {T : C.Real}

def names (T : C.Real) (k : C.Num) (Y : C.Num → Prop) :=
  ∀ s, C.satAt T k s ↔ Y (C.rd s C.zero)

def Build (T : C.Real) (P : (C.Num → Prop) → C.Num → Prop) : Prop :=
  ∃ f : C.Num → C.Num, (Poly C [N] fun e => f e.2) ∧ ∀ k Y, names T k Y →
    ∀ s, C.satAt T (f k) s ↔ P Y s

namespace Build

variable {P Q : (C.Num → Prop) → C.Num → Prop}

theorem prior (T : C.Real) : Build T (fun Y s => Y (C.rd s C.zero)) :=
  ⟨id,Poly.last,fun _ _ h => h⟩

theorem congr (p : Build T P) (e : ∀ Y s, P Y s ↔ Q Y s) : Build T Q := by
  obtain ⟨f,r,h⟩ := p
  exact ⟨f,r,fun k Y a s => (h k Y a s).trans (e Y s)⟩

theorem neg (p : Build T P) (h : C.Clauses A T) : Build T (fun Y s => ¬ P Y s) := by
  obtain ⟨f,r,d⟩ := p
  refine ⟨fun k => C.pair (C.numeral 3) (f k),
    (Poly.const _).pair r,fun k Y b s => ?_⟩
  exact (h.neg _ s).trans (not_congr (d k Y b s))

theorem and (p : Build T P) (q : Build T Q) (h : C.Clauses A T) :
    Build T (fun Y s => P Y s ∧ Q Y s) := by
  obtain ⟨f,r,d⟩ := p
  obtain ⟨g,t,e⟩ := q
  refine ⟨fun k => C.pair (C.numeral 4) (C.pair (f k) (g k)),
    (Poly.const _).pair (r.pair t),fun k Y b s => ?_⟩
  exact (h.both _ _ s).trans (and_congr (d k Y b s) (e k Y b s))

theorem ex (p : Build T P) (h : C.Clauses A T) (i : ℕ) :
    Build T (fun Y s => ∃ m, P Y (C.put s (C.numeral i) m)) := by
  obtain ⟨f,r,d⟩ := p
  refine ⟨fun k => C.pair (C.numeral 5) (C.pair (C.numeral i) (f k)),
    (Poly.const _).pair ((Poly.const _).pair r),fun k Y b s => ?_⟩
  exact (h.quant _ _ s).trans (exists_congr fun _ => d k Y b _)

end Build

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
