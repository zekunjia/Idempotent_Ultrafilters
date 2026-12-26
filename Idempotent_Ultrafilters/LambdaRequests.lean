module

public import Idempotent_Ultrafilters.LambdaLogicSpec
public import Idempotent_Ultrafilters.LambdaCount

/-! # Finite consistent conditions and witness requests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

/-- A finite consistent list over an arbitrary finite variable context. -/
structure World (S : Logic) where
  ctx : Ctx
  hyp : List (Form ctx)
  safe : ¬ S.derives hyp .bot

abbrev Request := (Σ Γ : Ctx, Form Γ) ⊕ (Σ Γ : Ctx, Σ t : Ty, Form (t :: Γ))

variable {S : Logic}

def Logic.Decides (S : Logic) (H : List (Form Γ)) (p : Form Γ) := S.derives H p ∨ S.derives H p.neg

def Logic.Answers (S : Logic) (H : List (Form Γ)) (p : Form (σ :: Γ)) :=
  S.derives H (Form.ex σ p).neg ∨ ∃ x : Term Γ σ, S.derives H (p.inst x)

theorem decide_one {H : List (Form Γ)} (s : ¬ S.derives H .bot) (p : Form Γ) :
    ∃ L : List (Form Γ), H ⊆ L ∧ ¬ S.derives L .bot ∧ S.Decides L p := by
  by_cases d : S.derives H p
  · exact ⟨H,List.Subset.refl _,s,Or.inl d⟩
  exact ⟨p.neg::H,List.subset_cons_of_subset _ (List.Subset.refl _),
    fun e => d (S.classical e),Or.inr S.first⟩

theorem answer_one (a : S.allow σ) {H : List (Form Γ)} (p : Form (σ::Γ))
    (d : ¬ S.derives H (Form.ex σ p).neg) :
    ¬ S.derives (p::up H σ) .bot := by
  intro h
  apply d
  apply S.intro
  apply S.obtain a S.first
  exact S.mono h (under (List.subset_cons_of_subset _ (List.Subset.refl _)))

theorem answer_fresh (S : Logic) (p : Form (σ :: Γ)) (H : List (Form Γ)) :
    S.Answers (p::up H σ) (p.subst (Subst.lift (fun v => .var (Var.succ (τ := σ) v)))) := by
  refine Or.inr ⟨.var .zero,?_⟩
  rw [Form.inst_up]
  exact S.first

theorem issue : ∃ f : ℕ → Request, ∀ r : Request, ∀ n : ℕ, ∃ m ≥ n, f m = r := by
  have : Nonempty Request := ⟨.inl ⟨[],.bot⟩⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat Request
  refine ⟨fun n => g n.unpair.1,fun r n => ?_⟩
  obtain ⟨i,rfl⟩ := hg r
  exact ⟨Nat.pair i n,Nat.right_le_pair _ _,by simp only [Nat.unpair_pair]⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
