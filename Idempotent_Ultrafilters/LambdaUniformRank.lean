module

public import Idempotent_Ultrafilters.LambdaOpRows
public import Idempotent_Ultrafilters.LambdaSample

/-! # Uniform iteration of fixed templates at internal indices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame}

theorem Truth.table (ht : C.Truth) {B : C.Num → Prop} (a : Numeric C [N] fun e => B e.2) :
    ∃ t, C.Ranked B t := by
  obtain ⟨b,hb⟩ := a.abstract
  obtain ⟨t,h⟩ := ht b
  exact ⟨t,fun z => (h.1 _).trans (hb _),h.2⟩

theorem Ranked.iterate {B : C.Num → Prop} {t : C.Real} (h : C.Ranked B t)
    (hu : C.Projects) (p q : Internal.Truth.Expr) :
    ∃ Y : C.Num → C.Num → Prop, Binary C Y ∧ (∀ z, Y C.zero z ↔ C.run B B q z) ∧
      ∀ i z, Y (C.succ i) z ↔ C.run B (Y i) p z :=
  ⟨(Block.stages p q).sample t, Block.sample_test _ _ Poly.last.wk Poly.last,
    (Block.base h p q).sample_iff, fun i => (Block.next h p q (Block.stable hu h p q i)).sample_iff⟩

theorem Truth.iterate (ht : C.Truth) (hu : C.Projects) {B : C.Num → Prop}
    (a : Numeric C [N] fun e => B e.2) (p : Internal.Truth.Expr) :
    ∃ Y : C.Num → C.Num → Prop, Binary C Y ∧ (∀ z, Y C.zero z ↔ B z) ∧
      ∀ i z, Y (C.succ i) z ↔ C.run B (Y i) p z := by
  obtain ⟨t,h⟩ := ht.table a
  obtain ⟨Y,y,b,g⟩ := h.iterate hu p (.probe .arg)
  exact ⟨Y,y,fun z => by simpa only [run,value_arg] using b z,g⟩

theorem Truth.iterations (ht : C.Truth) : C.Iterations :=
  ⟨fun hu _ a p => ht.iterate hu a p⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
