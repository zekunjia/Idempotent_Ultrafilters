module

public import Idempotent_Ultrafilters.LambdaOpAgreement
public import Idempotent_Ultrafilters.LambdaDisjointCode

/-! # Uniform Baire approximation for existential iteration tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed} {B : C.Num → C.Real → Prop}

theorem Approx.reindex (a : C.Approx B) {f : C.Num → C.Num}
    (d : Poly C [N] (fun e => f e.2)) : C.Approx fun i X => B (f i) X := by
  obtain ⟨A,D,m,r,b,s,k,h⟩ := a
  exact ⟨fun i => A (f i),D,m.on d.wk Poly.last,fun i => r _,b,s,k,fun X q h' i => h _ q h' _⟩

namespace Op

theorem approx (p : Op C) (hu : C.Projects) (ht : C.Iterations)
    (b : ∀ X, Numeric C [N] fun e => B e.2 X) (a : C.Approx B) :
    C.Approx (p.accepts B) := by
  obtain ⟨A,D,m,r,d,s,k,h⟩ := a
  obtain ⟨O,o,t⟩ := p.lift.iterate hu ht (A := initial C A) (m.on Poly.last.left Poly.last.right)
  have up := sections_up hu o t r
  have start : C.Generic fun X => ∀ z, B z X ↔ C.Hits X (A z) := ⟨D,d,s,k,h⟩
  obtain ⟨E,e,v,g,f⟩ := start.inter (p.correct hu o up)
  refine ⟨fun i => sections C O (C.left i) (C.right i),E,
    o.on Poly.last.wk.left (Poly.last.wk.right.pair Poly.last),fun _ => up _ _,e,v,g,?_⟩
  intro X bits hits
  obtain ⟨init,correctness⟩ := f X bits hits
  exact accepts_iff hu ht o t correctness (b X) init

end Op

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
