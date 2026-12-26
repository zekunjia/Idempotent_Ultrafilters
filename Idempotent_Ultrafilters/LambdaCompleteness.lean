module

public import Idempotent_Ultrafilters.LambdaSatisfaction

/-!
# Completeness for deciding chains

Every derivation is valid under assignments of coherent threads. Conversely
an underivable conclusion admits a chain starting with its negation and
the given hypotheses. At this initial stage a variable is interpreted by
the thread of its successive weakenings.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Filter

variable {Γ : Ctx} {H : List (Form Γ)} {p : Form Γ}

variable {S : Logic}

theorem Diagram.proof {C : Diagram S} {e : Assignment C.tower Γ}
    (d : S.derives H p) (h : ∀ q ∈ H, C.Holds e q) : C.Holds e p := by
  induction H generalizing p with
  | nil =>
    exact Eventually.of_forall fun n =>
      S.mono (S.subst d (e.atStage n)) (List.nil_subset _)
  | cons q H ih =>
    have a := ih (S.intro d) (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have b := h q (List.mem_cons_self ..)
    exact (a.and b).mono fun _ g => S.mp g.1 g.2

theorem realize (W : World S) :
    ∃ C : Diagram S, ∃ e : Assignment C.tower W.ctx, ∀ q ∈ W.hyp, C.Holds e q := by
  obtain ⟨C,rfl⟩ := chain W
  let e : Assignment C.tower (C.stage 0).ctx :=
    fun v => C.tower.extend (n := 0) (.var v)
  refine ⟨C,e,fun q hq => Eventually.of_forall fun n => ?_⟩
  exact C.move (Nat.zero_le n) (p := q) (S.hyp hq)

theorem Logic.complete (S : Logic) (h : ∀ C : Diagram S, ∀ e : Assignment C.tower Γ,
    (∀ q ∈ H, C.Holds e q) → C.Holds e p) : S.derives H p := by
  by_contra bad
  have safe : ¬ S.derives (p.neg :: H) .bot := fun d => bad (S.classical d)
  obtain ⟨C,e,ok⟩ := realize (S := S) ⟨Γ,p.neg :: H,safe⟩
  exact (ok p.neg (List.mem_cons_self ..)).neg
    (h C e (fun q hq => ok q (List.mem_cons_of_mem _ hq)))

theorem Chain.proof {rules : ArithmeticRules} {C : Chain rules} {e : Assignment C.tower Γ}
    (d : Proof false H p rules) (h : ∀ q ∈ H, C.Holds e q) : C.Holds e p :=
  Diagram.proof (C := C) d h

theorem complete (h : ∀ C : Chain, ∀ e : Assignment C.tower Γ,
    (∀ q ∈ H, C.Holds e q) → C.Holds e p) : Proves H p :=
  allLogic.complete h

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
