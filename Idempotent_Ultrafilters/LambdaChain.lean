module

public import Idempotent_Ultrafilters.LambdaCondition
public import Idempotent_Ultrafilters.LambdaThread

/-! # Simultaneous decisions over all finite contexts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {S : Logic} {σ τ : Ty}

open Filter

theorem Extends.move {W U : World S} (e : Extends W U) {p : Form W.ctx} (d : S.derives W.hyp p) :
    S.derives U.hyp (p.subst e.inc.sub) := by
  apply S.mono (S.subst d e.inc.sub)
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact e.sub r hr

/-- The scheduling condition allows arbitrary finite initial segments. -/
structure Diagram (S : Logic) where
  stage : ℕ → World S
  inc : ∀ {n m}, n ≤ m → Extends (stage n) (stage m)
  fair : ∀ r : Request, ∀ n, ∃ m ≥ n, Serves (stage m) r

abbrev Chain (rules : ArithmeticRules := .indexed) := Diagram (allLogic rules)

theorem chain (W : World S) : ∃ C : Diagram S, C.stage 0 = W := by
  obtain ⟨r,fair⟩ := issue
  choose go ok using service (S := S)
  let a : ℕ → World S := Nat.rec W (fun i z => go z (r i))
  let one (n : ℕ) : Extends (a n) (a (n+1)) := Classical.choice (ok (a n) (r n)).1
  have extend {i j} (e : i ≤ j) : Nonempty (Extends (a i) (a j)) := by
    induction j, e using Nat.le_induction with
    | base => exact ⟨.refl _⟩
    | succ k _ ih => exact ⟨ih.some.trans (one k)⟩
  refine ⟨⟨a,fun e => (extend e).some,?_⟩,rfl⟩
  intro q n
  obtain ⟨m,le,rfl⟩ := fair q n
  exact ⟨m+1,le.trans (Nat.le_succ _),(ok (a m) (r m)).2⟩

namespace Diagram

variable (C : Diagram S)

def tower : Tower := ⟨fun i => (C.stage i).ctx,fun e => (C.inc e).inc⟩

abbrev At (n : ℕ) (p : Form (C.tower.ctx n)) := S.derives (C.stage n).hyp p

theorem move {n m : ℕ} (h : n ≤ m) {p : Form (C.tower.ctx n)} (d : C.At n p) :
    C.At m (p.subst (C.tower.inc h).sub) := (C.inc h).move d

theorem decides (n : ℕ) (p : Form (C.tower.ctx n)) :
    ∃ m, ∃ h : n ≤ m, S.Decides (C.stage m).hyp (p.subst (C.tower.inc h).sub) := by
  obtain ⟨m,h,e⟩ := C.fair (.inl ⟨_,p⟩) n
  exact ⟨m,h,e (C.tower.inc h)⟩

theorem answers (a : S.allow σ) (n : ℕ) (p : Form (σ::C.tower.ctx n)) :
    ∃ m, ∃ h : n ≤ m, S.Answers (C.stage m).hyp (p.subst (Subst.lift (C.tower.inc h).sub)) := by
  obtain ⟨m,h,e⟩ := C.fair (.inr ⟨_,σ,p⟩) n
  exact ⟨m,h,e a (C.tower.inc h)⟩

end Diagram

namespace Chain

theorem answers {rules : ArithmeticRules} (C : Chain rules) (n : ℕ) (p : Form (σ::C.tower.ctx n)) :
    ∃ m, ∃ h : n ≤ m, (allLogic rules).Answers (C.stage m).hyp (p.subst (Subst.lift (C.tower.inc h).sub)) :=
  Diagram.answers C trivial n p

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
