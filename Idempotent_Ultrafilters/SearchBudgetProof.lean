module

public import Idempotent_Ultrafilters.SearchBudgetDetection

/-! # The single open choice premise, isolated before syntax expansion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

open Expr

variable {Γ : Ctx} {H : List (Sentence Γ)} {u : Var Γ F}

theorem total (r : inputs u ∈ H) :
    Trace H (.all real (.ex num (matrix u))) := by
  apply Trace.gen
  let b := Sentence.ex num (matrix u)
  let a := detected (.succ u) .zero
  have e : Trace (extend H R) (.imp a (hasZero .zero)) :=
    detected_to_zero (u := .succ u) (.hyp (List.mem_map.mpr ⟨_,r,rfl⟩)) .zero
  apply Trace.classical
  have pos : Trace (b.neg::extend H R) a :=
    .classical (.mp top.add (.witness zero (.intro (Trace.absurd (.mp top.add top)))))
  apply Trace.obtain (Trace.mp e.add pos)
  exact .mp (Trace.add (Trace.hyp (H := extend (b.neg::extend H R) N) (p := b.wk.neg)
    (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)))
    (.witness (.var .zero) (.intro top.add))

def conditional (u : Var Γ F) :=
  Sentence.imp (inputs u) (.imp (select u) (.ex fn (searches .zero)))

/-- No functional substitution of equals and no sigma induction are
needed, even at intermediate steps. -/
theorem certificate (u : Var Γ F) : Trace [] (conditional u) := by
  apply Trace.intro
  apply Trace.intro
  let H := [select u,inputs u]
  have d : Trace H (.ex fn (selected (.succ u) .zero)) :=
    .mp top (total (u := u) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  apply Trace.obtain d
  apply Trace.witness (.var .zero)
  change Trace _ (searches .zero)
  apply Trace.gen
  let J := extend (selected (.succ u) .zero::extend H F) R
  have g : Trace J (selected (.succ (.succ u)) (.succ .zero)) :=
    .hyp (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)
  have r : inputs (.succ (.succ u)) ∈ J :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl⟩),rfl⟩
  exact .intro (.mp (g.spec (.var .zero)).add (.mp (zero_to_detected r .zero).add top))

end Idempotent_Ultrafilters.Higher.Lambda.Budget
