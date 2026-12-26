module

public import Idempotent_Ultrafilters.LambdaOpDecision

/-! # Evaluating finite operations on a common generic input -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

variable {C : Frame indexed}

variable {O : C.Num → C.Num → Prop}

def Correct (p : Op C) (O : C.Num → C.Num → Prop) (X : C.Real) : Prop :=
  ∀ r (Y : C.Num → Prop), (∀ z, Y z ↔ C.Hits X (sections C O r z)) →
    ∀ z, p.eval Y z ↔ C.Hits X (p.opened (sections C O r) z)

theorem correct (p : Op C) (hu : C.Projects) (a : Binary C O)
    (up : ∀ r z, C.Up (sections C O r z)) : C.Generic (p.Correct O) := by
  induction p with
  | test P d =>
    apply Frame.Generic.always
    intro X _ r Y _ z
    exact ⟨fun h => ⟨C.zero,C.empty_along X,h⟩,fun ⟨_,_,h⟩ => h⟩
  | read => exact .always fun _ _ _ _ h => h
  | neg p ih =>
    apply (ih.inter (p.decide hu a up)).mono
    rintro X ⟨g,d⟩ r Y h z
    exact (not_congr (g r Y h z)).trans (Frame.hits_avoid (p.up (up r) z) (d r z))
  | conj p q ih jh =>
    apply (ih.inter jh).mono
    rintro X ⟨g,k⟩ r Y h z
    refine (and_congr (g r Y h z) (k r Y h z)).trans ?_
    constructor
    · exact fun ⟨b,c⟩ => b.inter c (p.up (up r) z) (q.up (up r) z)
    · rintro ⟨w,t,b,c⟩
      exact ⟨⟨w,t,b⟩,⟨w,t,c⟩⟩
  | ex p ih =>
    apply ih.mono
    intro X g r Y h z
    rw [eval]
    refine (exists_congr fun i => g r Y h (C.pair z i)).trans ?_
    exact ⟨fun ⟨i,w,t,k⟩ => ⟨w,t,i,k⟩,fun ⟨w,t,i,k⟩ => ⟨i,w,t,k⟩⟩
  | pre f _ p ih => exact ih.mono fun _ g r Y h z => g r Y h (f z)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
