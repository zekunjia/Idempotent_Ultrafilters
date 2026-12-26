module

public import Idempotent_Ultrafilters.LambdaOpenCode
public import Idempotent_Ultrafilters.LambdaTwins

/-! # Combining dense requirements for generic inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame indexed} {P Q : C.Real → Prop}

def Generic (C : Frame indexed) (P : C.Real → Prop) : Prop :=
  ∃ D : C.Num → C.Num → Prop, Binary C D ∧ (∀ i, C.Up (D i)) ∧ (∀ i, C.Dense (D i)) ∧
    ∀ X, C.Bits X → (∀ i, C.Hits X (D i)) → P X

namespace Generic

theorem always (h : ∀ X, C.Bits X → P X) : C.Generic P :=
  ⟨fun _ _ => C.zero = C.zero,Numeric.zero (.const C.zero),fun _ _ _ _ a => a,
    fun _ p => ⟨p,C.prefix_refl p,rfl⟩,fun X b _ => h X b⟩

theorem mono (a : C.Generic P) (h : ∀ X, P X → Q X) : C.Generic Q := by
  obtain ⟨D,d,u,f,g⟩ := a
  exact ⟨D,d,u,f,fun X b m => h X (g _ b m)⟩

theorem inter (a : C.Generic P) (b : C.Generic Q) : C.Generic fun X => P X ∧ Q X := by
  obtain ⟨D,d,t,f,g⟩ := a
  obtain ⟨E,e,s,k,l⟩ := b
  refine ⟨fun i p => D i p ∧ E i p,Numeric.and d e,fun i => (t i).inter (s i),
    fun i => (f i).inter (k i) (t i),?_⟩
  intro X h m
  constructor
  · apply g X h
    intro i
    obtain ⟨p,v,y,_⟩ := m i
    exact ⟨p,v,y⟩
  · apply l X h
    intro i
    obtain ⟨p,v,_,y⟩ := m i
    exact ⟨p,v,y⟩

theorem decide (hu : C.Projects) {O : C.Num → C.Num → Prop}
    (a : Binary C O) (up : ∀ i, C.Up (O i)) :
    C.Generic fun X => ∀ i, C.Hits X (C.Decision (O i)) :=
  ⟨_,decision_test hu a,fun i => decision_up (up i),fun _ => C.decision_dense _,fun _ _ m => m⟩

end Generic

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
