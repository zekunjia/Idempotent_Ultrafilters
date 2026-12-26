module

public import Idempotent_Ultrafilters.FcFusion
public import Idempotent_Ultrafilters.FcCount

/-! # Decisions and witnessed existential formulas for restricted combinators -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ : Ctx} {σ : Ty}

structure World (rules : ArithmeticRules) where
  ctx : Ctx
  hyp : List (Form ctx)
  safe : ¬ Proof false hyp .bot rules

abbrev Request := (Σ Γ : Ctx, Form Γ) ⊕ (Σ Γ : Ctx, Σ t : Ty, Form (t :: Γ))

def Decides (rules : ArithmeticRules) (H : List (Form Γ)) (p : Form Γ) : Prop :=
  Proof false H p rules ∨ Proof false H p.neg rules

def Answers (rules : ArithmeticRules) (H : List (Form Γ)) (p : Form (σ :: Γ)) : Prop :=
  Proof false H (Form.ex σ p).neg rules ∨ ∃ x : Term Γ σ, Proof false H (p.inst x) rules

variable {rules : ArithmeticRules}

theorem decide_one {H : List (Form Γ)} (s : ¬ Proof false H .bot rules) (p : Form Γ) :
    ∃ L : List (Form Γ), H ⊆ L ∧ ¬ Proof false L .bot rules ∧ Decides rules L p := by
  by_cases d : Proof false H p rules
  · exact ⟨H,List.Subset.refl _,s,Or.inl d⟩
  exact ⟨p.neg::H,List.subset_cons_of_subset _ (List.Subset.refl _),
    fun e => d (.classical e),Or.inr first⟩

/-- A fresh variable is needed only if the existential cannot be refuted.
No closed term of its type is presumed. -/
theorem answer_one {H : List (Form Γ)} (p : Form (σ :: Γ))
    (d : ¬ Proof false H (Form.ex σ p).neg rules) :
    ¬ Proof false (p::up H σ) .bot rules := by
  intro h
  apply d
  apply Proof.intro
  apply Proof.obtain first
  exact h.mono (under (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem answer_fresh (p : Form (σ :: Γ)) (H : List (Form Γ)) :
    Answers rules (p::up H σ) (p.subst (lift (fun v => .var (Var.there (s := σ) v)))) := by
  refine Or.inr ⟨.var .here,?_⟩
  rw [Form.inst_up]
  exact first

theorem issue : ∃ f : ℕ → Request, ∀ r : Request, ∀ n : ℕ, ∃ m ≥ n, f m = r := by
  have : Nonempty Request := ⟨.inl ⟨[],.bot⟩⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat Request
  refine ⟨fun n => g n.unpair.1,fun r n => ?_⟩
  obtain ⟨i,rfl⟩ := hg r
  exact ⟨Nat.pair i n,Nat.right_le_pair _ _,by simp only [Nat.unpair_pair]⟩

end Idempotent_Ultrafilters.Higher.Fc.Henkin
