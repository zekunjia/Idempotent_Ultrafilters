module

public import Idempotent_Ultrafilters.LambdaOpUp

/-! # Simultaneous approximation at every internal stage -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op

variable {indexed : Bool}

variable {C : Frame indexed}

variable {A O Y : C.Num → C.Num → Prop} {p : Op C} {X : C.Real}

theorem hits_congr {P Q : C.Num → Prop} (e : ∀ w, P w ↔ Q w) :
    C.Hits X P ↔ C.Hits X Q :=
  exists_congr fun w => and_congr Iff.rfl (e w)

theorem agrees (hu : C.Projects) (d : Binary C O) (a : p.lift.Rows (initial C A) O)
    (h : p.Correct O X) {B : C.Num → Prop} (init : ∀ z, B z ↔ C.Hits X (A z))
    (y : Binary C Y) (rows : p.Rows B Y) :
    ∀ r z, Y r z ↔ C.Hits X (sections C O r z) := by
  apply Numeric.induct (P := fun r => ∀ z, Y r z ↔ C.Hits X (sections C O r z))
    (d.matches_test hu y X)
  · intro z
    exact (rows.1 z).trans ((init z).trans (hits_congr (initial_eq a z)).symm)
  · intro r ih z
    exact (rows.2 r z).trans ((h r _ ih z).trans (hits_congr (section_step a r z)).symm)

def accepts (p : Op C) (B : C.Num → C.Real → Prop) (i : C.Num) (X : C.Real) :=
  ∃ t : C.Real, p.Rows (fun z => B z X) (C.column t) ∧
    C.column t (C.left i) (C.right i)

theorem accepts_iff (hu : C.Projects) (ht : C.Iterations) (d : Binary C O)
    (a : p.lift.Rows (initial C A) O) (h : p.Correct O X) {B : C.Num → C.Real → Prop}
    (b : Numeric C [N] fun e => B e.2 X) (init : ∀ z, B z X ↔ C.Hits X (A z))
    (i : C.Num) : p.accepts B i X ↔ C.Hits X (sections C O (C.left i) (C.right i)) := by
  have agree (t) (rows : p.Rows (fun z => B z X) (C.column t)) :=
    agrees hu d a h init (Y := C.column t) (Numeric.column t Poly.last.wk Poly.last) rows
  constructor
  · rintro ⟨t,tb,k⟩
    exact (agree t tb _ _).mp k
  · intro k
    obtain ⟨t,tb⟩ := p.table hu ht (A := fun z => B z X) b
    exact ⟨t,tb,(agree t tb _ _).mpr k⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Op
