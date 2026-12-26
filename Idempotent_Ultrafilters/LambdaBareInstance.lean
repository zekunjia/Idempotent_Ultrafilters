module

public import Idempotent_Ultrafilters.LambdaBareForm
public import Idempotent_Ultrafilters.LambdaBareClash

/-! # An internal disagreement for every expanded arithmetic formula -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

open CoreSearch

def binaryTest : Form (R::Γ) :=
  let t : Term (N::R::Γ) N := .app (.var (.succ .zero)) (.var .zero)
  (Form.all N ((Form.eq t .zero).or (.eq t (.succ .zero))))

def mismatch (u : Var Γ F) (p : Form (R::Γ)) : Form Γ :=
  .ex R (.and binaryTest (((mem (.var (.succ u)) (.var .zero)).iff p).neg))

omit [C.Selects] in
theorem holds_binaryTest (e : Assignment C.tower (R::Γ)) :
    C.Holds e binaryTest ↔ C.Binary (embed C (e .zero)) := by
  rw [binaryTest,Chain.holds_all]
  simp only [Chain.holds_or,Chain.holds_eq,Chain.val_app,Chain.val_var,Chain.val_zero,
    Chain.val_succ]
  refine ⟨fun h i => ?_,fun h a => h (embed C a)⟩
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  exact h a

omit [C.Selects] in
theorem mismatch_of (e : Assignment C.tower Γ) (u : Var Γ F) (p : Form (R::Γ))
    {x : Elem C R} (hx : C.Binary x)
    (h : ¬ (apply C (embed C (e u)) x = C.zero ↔ C.Holds (Assignment.cons (repr C x) e) p)) :
    C.Holds e (mismatch u p) := by
  apply Chain.holds_ex.mpr
  refine ⟨repr C x,Chain.holds_and.mpr ⟨(holds_binaryTest _).mpr ?_,Chain.holds_neg.mpr ?_⟩⟩
  · change C.Binary (embed C (repr C x))
    rwa [embed_repr]
  rw [Chain.holds_iff,mem,Chain.holds_eq,Chain.val_app]
  change ¬ (apply C (embed C (e u)) (embed C (repr C x)) = C.zero ↔ _)
  rwa [embed_repr]

omit [C.Selects] in
theorem Arithmetic.bare {p : Form (R::Γ)} (a : Arithmetic p) (u : Var Γ F) (L : Expansion := defaultExpansion) :
    Bare [] (.imp (freeness u) (mismatch u (p.expand L))) := by
  apply (allLogic .recursion).complete
  intro C e _
  apply Chain.holds_imp.mpr
  intro h
  have dsel : Chain.Selects C := Chain.selects (u := u) (Chain.holds_and.mp h).1
  obtain ⟨x,hx,d⟩ := (a.cover (ReadEnv.input e) L).disagree h (Chain.zero C)
  exact mismatch_of e u (p.expand L) hx d

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
