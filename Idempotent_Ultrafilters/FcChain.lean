module

public import Idempotent_Ultrafilters.FcCondition
public import Idempotent_Ultrafilters.FcThread
public import Idempotent_Ultrafilters.FcTransport

/-!
# A fair chain of consistent combinator contexts

Decisions and requests for witnesses are interleaved cofinally.
A proof made at any stage transports to each later context.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {rules : ArithmeticRules}

theorem Extends.move {W U : World rules} (e : Extends W U) {p : Form W.ctx} (d : Proof false W.hyp p rules) :
    Proof false U.hyp (p.subst e.inc.sub) rules := by
  apply (d.subst e.inc.sub).mono
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact e.sub r hr

structure Chain (rules : ArithmeticRules := .indexed) where
  stage : ℕ → World rules
  inc : ∀ {n m}, n ≤ m → Extends (stage n) (stage m)
  fair : ∀ r : Request, ∀ n, ∃ m ≥ n, Serves (stage m) r

theorem chain (W : World rules) : ∃ C : Chain rules, C.stage 0 = W := by
  obtain ⟨requests,fair⟩ := issue
  choose nextStage step using service (rules := rules)
  let a : ℕ → World rules := Nat.rec W (fun i w => nextStage w (requests i))
  have extend {i j} (h : i ≤ j) : Nonempty (Extends (a i) (a j)) := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨.refl _⟩
    | succ j _ ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨f⟩ := (step (a j) (requests j)).1
      exact ⟨e.trans f⟩
  refine ⟨⟨a,fun h => (extend h).some,?_⟩,rfl⟩
  intro r n
  obtain ⟨j,hj,rfl⟩ := fair r n
  exact ⟨j+1,hj.trans (Nat.le_succ _),(step (a j) (requests j)).2⟩

namespace Chain

variable (C : Chain rules)

def tower : Tower := ⟨fun i => (C.stage i).ctx,fun e => (C.inc e).inc⟩

abbrev At (n : ℕ) (p : Form (C.tower.ctx n)) := Proof false (C.stage n).hyp p rules

theorem move {n m : ℕ} (h : n ≤ m) {p : Form (C.tower.ctx n)} (d : C.At n p) :
    C.At m (p.subst (C.tower.inc h).sub) := (C.inc h).move d

theorem decides (n : ℕ) (p : Form (C.tower.ctx n)) :
    ∃ m, ∃ h : n ≤ m, Decides rules (C.stage m).hyp (p.subst (C.tower.inc h).sub) := by
  obtain ⟨m,h,e⟩ := C.fair (.inl ⟨_,p⟩) n
  exact ⟨m,h,e (C.tower.inc h)⟩

theorem answers {σ : Ty} (n : ℕ) (p : Form (σ :: C.tower.ctx n)) :
    ∃ m, ∃ h : n ≤ m, Answers rules (C.stage m).hyp (p.subst (lift (C.tower.inc h).sub)) := by
  obtain ⟨m,h,e⟩ := C.fair (.inr ⟨_,σ,p⟩) n
  exact ⟨m,h,e (C.tower.inc h)⟩

end Chain

end Idempotent_Ultrafilters.Higher.Fc.Henkin
