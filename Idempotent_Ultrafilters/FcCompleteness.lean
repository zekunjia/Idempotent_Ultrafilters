module

public import Idempotent_Ultrafilters.FcQuantifiers
public import Idempotent_Ultrafilters.FcLimitRules

/-! # Completeness at closed formulas of the combinator language -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter

theorem Chain.proof {C : Chain rules} {e : Assignment C.tower Γ}
    {H : List (Form Γ)} {p : Form Γ} (d : Proof false H p rules)
    (h : ∀ q ∈ H, C.Holds e q) : C.Holds e p := by
  induction H generalizing p with
  | nil =>
    exact Eventually.of_forall fun n =>
      (d.subst (e.atStage n)).mono (List.nil_subset _)
  | cons q H ih =>
    have a := ih (Proof.intro d) (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have b := h q (List.mem_cons_self ..)
    exact (a.and b).mono fun _ g => Proof.mp g.1 g.2

theorem realize (W : World rules) (g : ∀ {t}, Var W.ctx t → Ground t) :
    ∃ C : Chain rules, ∃ e : Assignment C.tower W.ctx, ∀ q ∈ W.hyp, C.Holds e q := by
  obtain ⟨C,rfl⟩ := chain W
  let e : Assignment C.tower (C.stage 0).ctx := fun {t} v =>
    letI := g v
    C.tower.extend (n := 0) (.var v)
  refine ⟨C,e,fun q hq => Eventually.of_forall fun n => ?_⟩
  exact C.move (Nat.zero_le n) (p := q) (Proof.hyp hq)

theorem complete {H : List (Form [])} {p : Form []}
    (h : ∀ C : Chain rules, ∀ e : Assignment C.tower [],
      (∀ q ∈ H, C.Holds e q) → C.Holds e p) : Proof false H p rules := by
  by_contra bad
  have safe : ¬ Proof false (p.neg :: H) .bot rules := fun d => bad (.classical d)
  obtain ⟨C,e,ok⟩ := realize ⟨[],p.neg :: H,safe⟩ (fun v => nomatch v)
  exact (ok p.neg (List.mem_cons_self ..)).neg
    (h C e (fun q hq => ok q (List.mem_cons_of_mem _ hq)))

end Idempotent_Ultrafilters.Higher.Fc.Henkin
