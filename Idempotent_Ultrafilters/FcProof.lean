module

public import Idempotent_Ultrafilters.FcEquations

/-!
# Classical typed natural deduction and soundness

The weak rules permit quantifier-free and existential-numerical
induction, and quantifier-free choice at (1,0), with arbitrary
parameters. The larger system drops these matrix restrictions.
Choice at (0,0) is not a rule in either system.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Ty

variable {Γ : Ctx} {t : Ty}

def Form.neg (p : Form Γ) : Form Γ := .imp p .bot
def Form.or (p q : Form Γ) : Form Γ := .imp p.neg q
def Form.iff (p q : Form Γ) : Form Γ := .and (.imp p q) (.imp q p)

theorem Form.holds_neg (p : Form Γ) (e : Env Γ) : p.neg.holds e ↔ ¬ p.holds e := Iff.rfl

theorem Form.holds_or (p q : Form Γ) (e : Env Γ) :
    (p.or q).holds e ↔ p.holds e ∨ q.holds e := by
  change (¬ p.holds e → q.holds e) ↔ _
  tauto

theorem Form.holds_iff (p q : Form Γ) (e : Env Γ) :
    (p.iff q).holds e ↔ (p.holds e ↔ q.holds e) :=
  iff_iff_implies_and_implies.symm

def advance : Sub (N::Γ) (N::Γ)
  | _, .here => Term.succ (.var .here)
  | _, .there v => .var (.there v)

def choose (n : ℕ) : Sub (N :: low n :: Γ) (low n :: arr n N :: Γ)
  | _, .here => .app n N (.var (.there .here)) (.var .here)
  | _, .there .here => .var .here
  | _, .there (.there v) => .var (.there (.there v))

def choice (n : ℕ) (p : Form (N :: low n :: Γ)) : Form Γ :=
  .imp (.all (low n) (.ex N p)) (.ex (arr n N) (.all (low n) (p.subst (choose n))))

theorem choice_iff (n : ℕ) (p : Form (N :: low n :: Γ)) (e : Env Γ) :
    (choice n p).holds e ↔
      ((∀ x : Val (low n), ∃ y : Val N, p.holds (push y (push x e))) →
        ∃ f : Val (arr n N), ∀ x : Val (low n), p.holds (push (ap n N f x) (push x e))) := by
  rw [choice,Form.holds]
  apply imp_congr_right
  intro _
  refine exists_congr fun f => forall_congr' fun x => ?_
  rw [Form.holds_subst]
  have h : (fun {u} (v : Var (N::low n::Γ) u) =>
      (choose n v).eval (push x (push f e))) = (push (ap n N f x) (push x e) : Env _) := by
    funext u v
    match v with
    | .here | .there .here => rfl
    | .there (.there _) => cases u <;> rfl
  rw [h]

theorem advance_iff (p : Form (N::Γ)) (e : Env Γ) (x : ℕ) :
    (p.subst advance).holds (push (t := N) x e) ↔ p.holds (push (t := N) (x+1) e) := by
  have h : (fun {u} (v : Var (N::Γ) u) => (advance v).eval (push (t := N) x e)) =
      (push (t := N) (x+1) e : Env _) := by
    funext u v
    cases v <;> rfl
  rw [Form.holds_subst,h]

def up (H : List (Form Γ)) (t : Ty) := H.map (fun p => p.wk (u := t))

/-- Quantifier-free matrices allow parameters of any type, but
the equations in them are numerical. -/
inductive QF {Γ : Ctx} : Form Γ → Prop where
  | eq (x y : Term Γ N) : QF (.eq x y)
  | bot : QF .bot
  | imp {p q : Form Γ} : QF p → QF q → QF (.imp p q)
  | and {p q : Form Γ} : QF p → QF q → QF (.and p q)

inductive Inductible {Γ : Ctx} : Form Γ → Prop where
  | matrix {p : Form Γ} : QF p → Inductible p
  | sigma {p : Form (N::Γ)} : QF p → Inductible (.ex N p)

/-- Setting `full` to false imposes the syntactic side conditions.
The full variant is useful for giving stronger nonderivability results. -/
inductive Proof (full : Bool) : {Γ : Ctx} → List (Form Γ) → Form Γ → optParam ArithmeticRules .indexed → Prop where
  | hyp {rules : ArithmeticRules} {Γ H} {p : Form Γ} (h : p ∈ H) : Proof full H p rules
  | intro {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full (p::H) q rules → Proof full H (.imp p q) rules
  | mp {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H (.imp p q) rules → Proof full H p rules → Proof full H q rules
  | classical {rules : ArithmeticRules} {Γ H} {p : Form Γ} : Proof full (p.neg::H) .bot rules → Proof full H p rules
  | conj {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H p rules → Proof full H q rules → Proof full H (.and p q) rules
  | left {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H (.and p q) rules → Proof full H p rules
  | right {rules : ArithmeticRules} {Γ H} {p q : Form Γ} : Proof full H (.and p q) rules → Proof full H q rules
  | gen {rules : ArithmeticRules} {Γ H t} {p : Form (t::Γ)} : Proof full (up H t) p rules → Proof full H (.all t p) rules
  | spec {rules : ArithmeticRules} {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) :
      Proof full H (.all t p) rules → Proof full H (p.inst x) rules
  | witness {rules : ArithmeticRules} {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) :
      Proof full H (p.inst x) rules → Proof full H (.ex t p) rules
  | obtain {rules : ArithmeticRules} {Γ H t} {q : Form Γ} {p : Form (t::Γ)} :
      Proof full H (.ex t p) rules → Proof full (p::up H t) q.wk rules → Proof full H q rules
  | refl {rules : ArithmeticRules} {Γ H t} (x : Term Γ t) : Proof full H (.eq x x) rules
  | replace {rules : ArithmeticRules} {Γ H t} {x y : Term Γ t} (p : Form (t::Γ)) :
      Proof full H (.eq x y) rules → Proof full H (p.inst x) rules → Proof full H (p.inst y) rules
  | ext {rules : ArithmeticRules} {Γ H n t} {f g : Term Γ (arr n t)} :
      Proof full H (.all (low n) (.eq (.app n t f.wk (.var .here))
        (.app n t g.wk (.var .here)))) rules → Proof full H (.eq f g) rules
  | defining {rules : ArithmeticRules} {Γ H t} {x y : Term Γ t} : Equation Γ x y rules → Proof full H (.eq x y) rules
  | nonzero {rules : ArithmeticRules} {Γ H} (x : Term Γ N) : Proof full H (Form.eq x.succ (.num 0)).neg rules
  | injective {rules : ArithmeticRules} {Γ H} (x y : Term Γ N) :
      Proof full H (.imp (.eq x.succ y.succ) (.eq x y)) rules
  | induction {rules : ArithmeticRules} {Γ H} (p : Form (N::Γ)) (h : full = true ∨ Inductible p) :
      Proof full H (p.inst (.num 0)) rules →
      Proof full (p::up H N) (p.subst advance) rules → Proof full H (.all N p) rules
  | ac {rules : ArithmeticRules} {Γ H} (p : Form (N::R::Γ)) (h : full = true ∨ QF p) : Proof full H (choice 1 p) rules

abbrev Derives {Γ : Ctx} (H : List (Form Γ)) (p : Form Γ) := Proof true H p
abbrev Proves {Γ : Ctx} (H : List (Form Γ)) (p : Form Γ) := Proof false H p

abbrev BasicProof {Γ : Ctx} (H : List (Form Γ)) (p : Form Γ) := Proof false H p .elementary

variable {rules : ArithmeticRules}

theorem Proof.widen {full : Bool} {H : List (Form Γ)} {p : Form Γ} (d : Proof full H p rules) :
    Derives H p := by
  induction d with
  | hyp h => exact .hyp h
  | intro _ ih => exact .intro ih
  | mp _ _ ih jh => exact .mp ih jh
  | classical _ ih => exact .classical ih
  | conj _ _ ih jh => exact .conj ih jh
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | gen _ ih => exact .gen ih
  | spec x _ ih => exact .spec x ih
  | witness x _ ih => exact .witness x ih
  | obtain _ _ ih jh => exact .obtain ih jh
  | refl x => exact .refl x
  | replace p _ _ ih jh => exact .replace p ih jh
  | ext _ ih => exact .ext ih
  | defining he => exact .defining he.allow
  | nonzero x => exact .nonzero x
  | injective x y => exact .injective x y
  | induction p _ _ _ ih jh => exact .induction p (.inl rfl) ih jh
  | ac p _ => exact .ac p (.inl rfl)

def Models (e : Env Γ) (H : List (Form Γ)) := ∀ p ∈ H, p.holds e

theorem Models.cons {H : List (Form Γ)} {e : Env Γ} {p : Form Γ}
    (h : Models e H) (hp : p.holds e) : Models e (p::H) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact h q hq

theorem Models.up {H : List (Form Γ)} {e : Env Γ} (h : Models e H) (x : Val t) :
    Models (push x e) (up H t) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact (p.holds_wk x e).mpr (h p hp)

theorem Proof.sound {full : Bool} {H : List (Form Γ)} {p : Form Γ} (d : Proof full H p rules)
    (e : Env Γ) (h : Models e H) : p.holds e := by
  induction d with
  | hyp hp => exact h _ hp
  | intro _ ih => exact fun hp => ih e (h.cons hp)
  | mp _ _ ih jh => exact ih e h (jh e h)
  | classical _ ih => exact Classical.byContradiction fun hp => ih e (h.cons hp)
  | conj _ _ ih jh => exact ⟨ih e h,jh e h⟩
  | left _ ih => exact (ih e h).1
  | right _ ih => exact (ih e h).2
  | gen _ ih => exact fun x => ih _ (h.up x)
  | spec x _ ih => exact (Form.holds_inst _ _ _).mpr (ih e h (x.eval e))
  | witness x _ ih => exact ⟨x.eval e,(Form.holds_inst _ _ _).mp (ih e h)⟩
  | obtain _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih e h
    exact (Form.holds_wk _ x e).mp (jh _ ((h.up x).cons hx))
  | refl => rfl
  | replace p _ _ ih jh =>
    rw [Form.holds_inst,← (show _ = _ from ih e h)]
    exact (Form.holds_inst _ _ _).mp (jh e h)
  | @ext _ Γ H n t f g _ ih =>
    apply Fc.ext
    intro x
    exact (congrArg (fun a => ap n t a x) (f.eval_wk (u := low n) x e)).symm.trans
      ((show _ = _ from ih e h x).trans
        (congrArg (fun a => ap n t a x) (g.eval_wk (u := low n) x e)))
  | defining he => exact he.sound _
  | nonzero x => exact Nat.succ_ne_zero (x.eval e)
  | injective x y => exact @Nat.succ.inj (x.eval e) (y.eval e)
  | induction p _ _ _ ih jh =>
    intro n
    change ℕ at n
    induction n with
    | zero => exact (p.holds_inst _ _).mp (ih e h)
    | succ n g => exact (advance_iff p e n).mp (jh _ ((h.up _).cons g))
  | ac p _ =>
    apply (choice_iff 1 p e).mpr
    intro hq
    choose f hf using hq
    exact ⟨f,hf⟩

def emptyEnv : Env [] := fun v => nomatch v

theorem sound {p : Form []} (h : Derives [] p) : p.holds emptyEnv :=
  h.sound emptyEnv (fun _ hp => (List.not_mem_nil hp).elim)

end Idempotent_Ultrafilters.Higher.Fc
