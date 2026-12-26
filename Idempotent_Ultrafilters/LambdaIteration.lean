module

public import Idempotent_Ultrafilters.LambdaNumericLogic

/-!
# Unary comprehension and induction under numerical substitution -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {u : C.Functional} {Γ : Ctx}

namespace Numeric

theorem abstract {P : C.Num → Prop} (d : Numeric C [N] fun e => P e.2) :
    ∃ f : C.Real, ∀ i, C.read f i = C.zero ↔ P i := by
  obtain ⟨_,p,t⟩ := d
  obtain ⟨f,r⟩ := p (fun i => ((),i)) (by
    intro t v
    cases v with
    | zero => exact C.identity
    | succ v => nomatch v)
  exact ⟨f,fun i => (congrArg (· = C.zero) (r i)).to_iff.trans (t ((),i))⟩

theorem induct {P : C.Num → Prop} (d : Numeric C [N] fun e => P e.2)
    (hz : P C.zero) (hs : ∀ i, P i → P (C.succ i)) : ∀ i, P i := by
  obtain ⟨f,test⟩ := d.abstract
  have step (i) (h : C.read f i = C.zero) :=
    (test _).mpr (hs i ((test i).mp h))
  exact fun i => (test i).mp (C.real_induction f ((test _).mpr hz) step i)

end Numeric

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
