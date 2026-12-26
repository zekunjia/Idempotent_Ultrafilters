module

public import Idempotent_Ultrafilters.ArithmeticMinimalFcDetect

/-!
# Isolating the choice instance in degree-two search

The certificate has no choice constructor. Only at the final discharge
is choice applied to the implication between the two numerical atoms.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Minimal

open Ty Term Search SmallSearch

variable {Γ : Ctx} {H : List (Form Γ)} {u : Var Γ F}

theorem total (r : requirements u ∈ H) :
    Trace H (.all R (.ex N (matrix u))) := by
  apply Trace.gen
  let b := Form.ex N (matrix u)
  let a := detected (.there u) .here
  have e : Trace (up H R) (.imp a (hasZero .here)) :=
    detected_to_zero (u := .there u) (.hyp (List.mem_map.mpr ⟨_,r,rfl⟩)) .here
  apply Trace.classical
  have pos : Trace (b.neg::up H R) a :=
    .classical (.mp top.add (.witness zero (.intro (Trace.absurd (.mp top.add top)))))
  apply Trace.obtain (Trace.mp e.add pos)
  exact .mp (Trace.add (Trace.hyp (H := up (b.neg::up H R) N) (p := b.wk.neg)
    (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)))
    (.witness (.var .here) (.intro top.add))

def conditional (u : Var Γ F) :=
  Form.imp (requirements u) (.imp (choice 1 (matrix u)) (.ex F (searches .here)))

/-- No functional substitution of equals and no sigma induction are
needed, even at intermediate steps. -/
theorem certificate (u : Var Γ F) : Trace [] (conditional u) := by
  apply Trace.intro
  apply Trace.intro
  let H := [choice 1 (matrix u),requirements u]
  have d : Trace H (.ex F (selected (.there u) .here)) :=
    .mp top (total (u := u) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  apply Trace.obtain d
  apply Trace.witness (.var .here)
  change Trace _ (searches .here)
  apply Trace.gen
  let J := up (selected (.there u) .here::up H F) R
  have g : Trace J (selected (.there (.there u)) (.there .here)) :=
    .hyp (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)
  have r : requirements (.there (.there u)) ∈ J :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl⟩),rfl⟩
  exact .intro (.mp (g.spec (.var .here)).add (.mp (zero_to_detected r .here).add top))

theorem single_choice (u : Var Γ F) :
    BasicProof [requirements u] (.ex F (searches .here)) :=
  .mp (.mp (certificate u).basic.add Fc.first)
    (.ac _ (.inr (matrix_qf u)))

end Idempotent_Ultrafilters.Higher.Fc.Minimal
