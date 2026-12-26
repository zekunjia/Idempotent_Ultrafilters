module

public import Idempotent_Ultrafilters.SatSlots
public import Idempotent_Ultrafilters.SatPair

/-! # Defining the two coordinate projections arithmetically -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

open Internal

variable {C : Frame indexed} [C.SyntaxLaws] {A : C.Num → Prop} {T : C.Real}

namespace Graph

theorem left (h : C.Clauses A T) : Graph T C.left := by
  intro i j
  let k := i+j+1
  have u : i ≠ k := by unfold k; omega
  have v : j ≠ k := by unfold k; omega
  apply (((Basic.var C j).pair (Basic.var C k) (Basic.var C i) h).ex h k).congr
  intro _ s
  simp only [slot_other _ _ u,slot_self,slot_other _ _ v]
  constructor
  · rintro ⟨m,e⟩
    rw [← e,left_pair]
  intro e
  exact ⟨C.right (C.slot i s),by rw [← e,pair_left_right]⟩

theorem right (h : C.Clauses A T) : Graph T C.right := by
  intro i j
  let k := i+j+1
  have u : i ≠ k := by unfold k; omega
  have v : j ≠ k := by unfold k; omega
  apply (((Basic.var C k).pair (Basic.var C j) (Basic.var C i) h).ex h k).congr
  intro _ s
  simp only [slot_other _ _ u,slot_self,slot_other _ _ v]
  constructor
  · rintro ⟨m,e⟩
    rw [← e,right_pair]
  intro e
  exact ⟨C.left (C.slot i s),by rw [← e,pair_left_right]⟩

end Graph

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
