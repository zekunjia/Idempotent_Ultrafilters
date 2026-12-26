module

public import Idempotent_Ultrafilters.NumericalUniform

/-! # Case distinctions in a uniform register computation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {C : Frame} {Γ Δ Θ : Ctx} {σ τ : Ty}

open scoped Classical
open Search

theorem pick_value {indexed : Bool} (D : Frame indexed) (i a b : D.Num) :
    D.binary pickPrim (D.pair a b) i = if i = D.zero then a else b := by
  cases indexed
  · split
    · exact (D.localRules rfl).pickLeft a b i D.zero ‹_›
    · exact (D.localRules rfl).pickRight a b i D.zero ‹_›
  let p := ppick (.var 0) (.var 1) (.var 2)
  split
  · exact D.arith_if_zero (.var 0) p (.var 1)
      (fun x h => by unfold p; rw [eval_pick,ite_eq_left h]) (args3 i a b) ‹_›
  · exact D.arith_if_nonzero (.var 0) p (.var 2)
      (fun x h => by unfold p; rw [eval_pick,ite_eq_right h]) (args3 i a b) ‹_›

namespace Uniform

variable {x y a b : RegisterMap}

theorem branch (d : Uniform x) (p : Uniform a) (q : Uniform b) :
    Uniform fun D n => if x D n = D.zero then a D n else b D n := by
  obtain ⟨f,e⟩ := (p.pair q).binary d pickPrim
  exact ⟨f,fun D n => (e D n).trans (D.pick_value _ _ _)⟩

theorem equal (d : Uniform x) (e : Uniform y) (p : Uniform a) (q : Uniform b) :
    Uniform fun D n => if x D n = y D n then a D n else b D n := by
  have z := (d.binary e Primrec.nat_sub).binary (e.binary d Primrec.nat_sub) Primrec.nat_max
  obtain ⟨f,k⟩ := z.branch p q
  refine ⟨f,fun D n => (k D n).trans ?_⟩
  simp only [D.max_zero,D.eq_zero]

theorem less (d : Uniform x) (e : Uniform y) (p : Uniform a) (q : Uniform b) :
    Uniform fun D n => if D.LT (x D n) (y D n) then a D n else b D n := by
  obtain ⟨f,k⟩ := (e.binary d Primrec.nat_sub).branch q p
  refine ⟨f,fun D n => (k D n).trans ?_⟩
  by_cases l : D.binary Primrec.nat_sub (y D n) (x D n) = D.zero <;> simp [LT,l]

end Uniform

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
