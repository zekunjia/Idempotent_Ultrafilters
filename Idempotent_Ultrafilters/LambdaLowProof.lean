module

public import Idempotent_Ultrafilters.LambdaNormal
public import Idempotent_Ultrafilters.LambdaLogicSpec

/-!
# A calculus with three quantified sorts

The typed term language supplies definitional abbreviations. All quantifier
rules and replacement are restricted to the sorts of numbers, reals and
functionals on reals. A defining equation may be used at any type, but only
by observing the result of substitution into a numerical term.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

inductive Derive (rules : ArithmeticRules) : {Γ : Ctx} → List (Form Γ) → Form Γ → Prop where
  | hyp {Γ H} {p : Form Γ} (h : p ∈ H) : Derive rules H p
  | intro {Γ H} {p q : Form Γ} : Derive rules (p::H) q → Derive rules H (.imp p q)
  | mp {Γ H} {p q : Form Γ} : Derive rules H (.imp p q) → Derive rules H p → Derive rules H q
  | classical {Γ H} {p : Form Γ} : Derive rules (p.neg::H) .bot → Derive rules H p
  | conj {Γ H} {p q : Form Γ} : Derive rules H p → Derive rules H q → Derive rules H (.and p q)
  | left {Γ H} {p q : Form Γ} : Derive rules H (.and p q) → Derive rules H p
  | right {Γ H} {p q : Form Γ} : Derive rules H (.and p q) → Derive rules H q
  | gen {Γ H t} {p : Form (t::Γ)} (h : Small t) : Derive rules (up H t) p → Derive rules H (.all t p)
  | spec {Γ H t} {p : Form (t::Γ)} (h : Small t) (x : Term Γ t) :
      Derive rules H (.all t p) → Derive rules H (p.inst x)
  | witness {Γ H t} {p : Form (t::Γ)} (h : Small t) (x : Term Γ t) :
      Derive rules H (p.inst x) → Derive rules H (.ex t p)
  | obtain {Γ H t} {q : Form Γ} {p : Form (t::Γ)} (h : Small t) :
      Derive rules H (.ex t p) → Derive rules (p::up H t) q.wk → Derive rules H q
  | refl {Γ H} (x : Term Γ N) : Derive rules H (.eq x x)
  | replace {Γ H t} {x y : Term Γ t} (h : Small t) (p : Form (t::Γ)) :
      Derive rules H (Equal t x y) → Derive rules H (p.inst x) → Derive rules H (p.inst y)
  | defining {Γ H t} {x y : Term Γ t} (q : Term (t::Γ) N) (d : Equation Γ x y rules) :
      Derive rules H (.eq (q.inst x) (q.inst y))
  | nonzero {Γ H} (x : Term Γ N) : Derive rules H (Form.eq x.succ .zero).neg
  | injective {Γ H} (x y : Term Γ N) :
      Derive rules H (.imp (.eq x.succ y.succ) (.eq x y))
  | induction {Γ H} (p : Form (N::Γ)) (h : QF p) :
      Derive rules H (p.inst .zero) →
      Derive rules (p::up H N) (p.subst advance) → Derive rules H (.all N p)
  | ac {Γ H} (p : Form (N::R::Γ)) (h : QF p) : Derive rules H (choice R p)

variable {rules : ArithmeticRules}

variable {Γ Δ : Ctx} {H L : List (Form Γ)} {p : Form Γ}

theorem Derive.mono (d : Derive rules H p) (i : H ⊆ L) : Derive rules L p := by
  induction d with
  | hyp h => exact .hyp (i h)
  | intro _ ih => exact .intro (ih (under i))
  | mp _ _ ih jh => exact .mp (ih i) (jh i)
  | classical _ ih => exact .classical (ih (under i))
  | conj _ _ ih jh => exact .conj (ih i) (jh i)
  | left _ ih => exact .left (ih i)
  | right _ ih => exact .right (ih i)
  | gen h _ ih => exact .gen h (ih (raised i _))
  | spec h x _ ih => exact .spec h x (ih i)
  | witness h x _ ih => exact .witness h x (ih i)
  | obtain h _ _ ih jh => exact .obtain h (ih i) (jh (under (raised i _)))
  | refl x => exact .refl x
  | replace h p _ _ ih jh => exact .replace h p (ih i) (jh i)
  | defining q he => exact .defining q he
  | nonzero x => exact .nonzero x
  | injective x y => exact .injective x y
  | induction p h _ _ ih jh => exact .induction p h (ih i) (jh (under (raised i _)))
  | ac p h => exact .ac p h

theorem Derive.subst (d : Derive rules H p) (ρ : Subst Γ Δ) :
    Derive rules (H.map (fun q => q.subst ρ)) (p.subst ρ) := by
  induction d generalizing Δ with
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_, h, rfl⟩)
  | intro _ ih => exact .intro (ih ρ)
  | mp _ _ ih jh => exact .mp (ih ρ) (jh ρ)
  | classical _ ih => exact .classical (ih ρ)
  | conj _ _ ih jh => exact .conj (ih ρ) (jh ρ)
  | left _ ih => exact .left (ih ρ)
  | right _ ih => exact .right (ih ρ)
  | gen h _ ih =>
    have d := ih (Subst.lift ρ)
    rw [up_subst] at d
    exact .gen h d
  | spec h x _ ih =>
    rw [Form.inst_subst]
    exact .spec h (x.subst ρ) (ih ρ)
  | witness h x _ ih =>
    have d := ih ρ
    rw [Form.inst_subst] at d
    exact .witness h (x.subst ρ) d
  | obtain h _ _ ih jh =>
    have d := jh (Subst.lift ρ)
    rw [List.map_cons, up_subst, Form.wk_subst] at d
    exact .obtain h (ih ρ) d
  | refl x => exact .refl (x.subst ρ)
  | replace h p _ _ ih jh =>
    have a := ih ρ
    have b := jh ρ
    rw [Equal.subst] at a
    rw [Form.inst_subst] at b ⊢
    exact .replace h (p.subst (Subst.lift ρ)) a b
  | defining q he =>
    rw [Form.subst,Term.inst_subst,Term.inst_subst]
    exact .defining (q.subst (Subst.lift ρ)) (he.subst ρ)
  | nonzero x => exact .nonzero (x.subst ρ)
  | injective x y => exact .injective (x.subst ρ) (y.subst ρ)
  | induction p h _ _ ih jh =>
    have z := ih ρ
    have s := jh (Subst.lift ρ)
    rw [Form.inst_subst] at z
    rw [List.map_cons, up_subst, Form.advance_subst] at s
    exact .induction (p.subst (Subst.lift ρ)) (h.subst _) z s
  | ac p h =>
    rw [choice_subst]
    exact .ac _ (h.subst _)

theorem Derive.wk (d : Derive rules H p) (t : Ty) : Derive rules (up H t) p.wk :=
  d.subst (fun v => .var (.succ v))

abbrev logic (rules : ArithmeticRules) : Henkin.Logic where
  allow := Small
  derives := Derive rules
  hyp := Derive.hyp
  intro := Derive.intro
  mp := Derive.mp
  classical := Derive.classical
  conj := Derive.conj
  left := Derive.left
  right := Derive.right
  mono := Derive.mono
  subst := Derive.subst
  gen := Derive.gen
  spec := Derive.spec
  witness := Derive.witness
  obtain := Derive.obtain

theorem Derive.add (d : Derive rules H p) {q : Form Γ} : Derive rules (q::H) p := (logic rules).add d

theorem Derive.first : Derive rules (p::H) p := (logic rules).first

/-- The quantifier-free induction axiom follows from the induction rule. -/
theorem Derive.inductionScheme {a : Form (N::Γ)} (ha : QF a) :
    Derive rules [] (.imp (a.inst .zero)
      (.imp (.all N (.imp a (a.subst advance))) (.all N a))) := by
  apply Derive.intro
  apply Derive.intro
  apply Derive.induction a ha Derive.first.add
  let step := Form.imp a (a.subst advance)
  have d : Derive rules (up [.all N step, a.inst .zero] N)
      (.all N (step.subst (Subst.lift (fun v => .var (Var.succ (τ := N) v))))) :=
    Derive.first
  have e := d.spec (.inl rfl) (.var .zero)
  rw [Form.inst_up] at e
  exact e.add.mp Derive.first

end Idempotent_Ultrafilters.Higher.Lambda.Low
