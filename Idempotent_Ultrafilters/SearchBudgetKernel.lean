module

public import Idempotent_Ultrafilters.SearchBudgetLoops

/-!
# A rule restriction directly on the native terms and formulas

An open choice premise is permitted; there is no choice constructor.
Term conversions are numerical and are checked by the two explicit
computation relations. The legality predicates are only formation checks;
no conversion of a formula or of a hypothesis is a rule here.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Budget

variable {Γ : Ctx} {t : Ty}

namespace Syntax

def fit (l : Syntax) (x : Term Γ t) := match l with
  | loops => Strict.Fit x
  | combs => SK.Fit x

def legal (l : Syntax) (p : Form Γ) := match l with
  | loops => Strict.Legal p
  | combs => SK.Legal p

def reduces (l : Syntax) (x y : Term Γ N) := match l with
  | loops => Loops.Eval x y
  | combs => Combs.Head x y

def jump (l : Syntax) : Subst (N::Γ) (N::Γ) := match l with
  | loops => advance
  | combs => SK.advance

theorem fits (l : Syntax) (c : Short Γ) (x : Expr Γ t) : l.fit (l.term x) := by
  cases l
  · exact Loops.term_fit c x
  · exact Combs.term_fit x

theorem computes (l : Syntax) (c : Short Γ) {x y : Expr Γ N} (d : Compute x y) :
    l.reduces (l.term x) (l.term y) := by
  cases l
  · exact Loops.compute c d
  · exact Combs.compute d

theorem valid (l : Syntax) (c : Short Γ) (p : Sentence Γ) : l.legal (l.form p) := by
  cases l
  · change Strict.Legal _
    induction p with
    | eq x y => exact .eq (Loops.term_fit c x) (Loops.term_fit c y)
    | bot => exact .bot
    | imp _ _ i j => exact .imp (i c) (j c)
    | and _ _ i j => exact .and (i c) (j c)
    | all s _ i => exact .all s (i (c.cons s))
    | ex s _ i => exact .ex s (i (c.cons s))
  · change SK.Legal _
    induction p with
    | eq x y => exact .eq (.refl (Combs.term_fit x)) (.refl (Combs.term_fit y))
    | bot => exact .bot
    | imp _ _ i j => exact .imp (i c) (j c)
    | and _ _ i j => exact .and (i c) (j c)
    | all s _ i => exact .all (i (c.cons s))
    | ex s _ i => exact .ex (i (c.cons s))

theorem jump_exact (l : Syntax) :
    @subst (N::Γ) (N::Γ) l Expr.advance = @jump Γ l := by
  funext σ v
  cases l <;> cases v <;> rfl

end Syntax

inductive Kernel (l : Syntax) : {Γ : Ctx} → List (Form Γ) → Form Γ → Prop where
  | hyp {Γ H} {p : Form Γ} : p ∈ H → l.legal p → Kernel l H p
  | intro {Γ H} {p q : Form Γ} : l.legal p → Kernel l (p::H) q → Kernel l H (.imp p q)
  | mp {Γ H} {p q : Form Γ} : Kernel l H (.imp p q) → Kernel l H p → Kernel l H q
  | classical {Γ H} {p : Form Γ} : l.legal p → Kernel l (p.neg::H) .bot → Kernel l H p
  | left {Γ H} {p q : Form Γ} : Kernel l H (.and p q) → Kernel l H p
  | right {Γ H} {p q : Form Γ} : Kernel l H (.and p q) → Kernel l H q
  | gen {Γ H t} {p : Form (t::Γ)} :
      Small t → Kernel l (up H t) p → Kernel l H (.all t p)
  | spec {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) :
      Small t → l.fit x → Kernel l H (.all t p) → Kernel l H (p.inst x)
  | witness {Γ H t} {p : Form (t::Γ)} (x : Term Γ t) :
      Small t → l.fit x → l.legal p → Kernel l H (p.inst x) → Kernel l H (.ex t p)
  | obtain {Γ H t} {q : Form Γ} {p : Form (t::Γ)} :
      Small t → l.legal q → Kernel l H (.ex t p) → Kernel l (p::up H t) q.wk → Kernel l H q
  | refl {Γ H} (x : Term Γ N) : l.fit x → Kernel l H (.eq x x)
  | sym {Γ H} {x y : Term Γ N} : l.fit x → l.fit y → Kernel l H (.eq x y) → Kernel l H (.eq y x)
  | trans {Γ H} {x y z : Term Γ N} : l.fit x → l.fit y → l.fit z →
      Kernel l H (.eq x y) → Kernel l H (.eq y z) → Kernel l H (.eq x z)
  | congr {Γ H} {x y : Term Γ N} (b : Term (N::Γ) N) :
      l.fit x → l.fit y → l.fit b → Kernel l H (.eq x y) → Kernel l H (.eq (b.inst x) (b.inst y))
  | eqn {Γ H} {x y : Term Γ N} : l.reduces x y → Kernel l H (.eq x y)
  | nz {Γ H} : Kernel l (Γ := Γ) H (Form.eq (l.next .zero) .zero).neg
  | induct {Γ H} (p : Form (N::Γ)) : QF p → l.legal p → Kernel l H (p.inst .zero) →
      Kernel l (p::up H N) (p.subst l.jump) → Kernel l H (.all N p)

theorem Trace.expand (l : Syntax) {H : List (Sentence Γ)} {p : Sentence Γ} (d : Trace H p)
    (c : Short Γ) : Kernel l (l.ctx H) (l.form p) := by
  induction d with
  | hyp m => exact .hyp (List.mem_map.mpr ⟨_,m,rfl⟩) (l.valid c _)
  | intro _ i => exact .intro (l.valid c _) (i c)
  | mp _ _ i j => exact .mp (i c) (j c)
  | classical _ i => exact .classical (l.valid c _) (i c)
  | left _ i => exact .left (i c)
  | right _ i => exact .right (i c)
  | @gen Γ H t p s _ i =>
    apply Kernel.gen s
    rw [← Syntax.ctx_up]
    exact i (c.cons s)
  | @spec Γ H t p s x _ i =>
    rw [Syntax.form_inst]
    exact .spec _ s (l.fits c x) (i c)
  | @witness Γ H t p s x _ i =>
    specialize i c
    rw [Syntax.form_inst] at i
    exact .witness _ s (l.fits c x) (l.valid (c.cons s) _) i
  | @obtain Γ H t q p s _ _ i j =>
    refine .obtain s (l.valid c _) (i c) ?_
    rw [← Syntax.ctx_up,← Syntax.form_wk]
    exact j (c.cons s)
  | refl x => exact .refl _ (l.fits c x)
  | @sym _ _ x y _ i => exact .sym (l.fits c x) (l.fits c y) (i c)
  | @trans _ _ x y z _ _ i j =>
    exact .trans (l.fits c x) (l.fits c y) (l.fits c z) (i c) (j c)
  | @congr _ _ x y _ b i =>
    rw [Syntax.form,Syntax.term_inst,Syntax.term_inst]
    exact .congr _ (l.fits c x) (l.fits c y) (l.fits (c.cons num) b) (i c)
  | eqn e => exact .eqn (l.computes c e)
  | nz => exact .nz
  | @induct Γ H p f _ _ i j =>
    specialize i c
    specialize j (c.cons num)
    rw [Syntax.form_inst] at i
    rw [Syntax.form_subst,Syntax.jump_exact] at j
    refine .induct (l.form p) (l.form_qf f) (l.valid (c.cons num) _) i ?_
    rw [← Syntax.ctx_up]
    exact j

/-- An open derivation, in either native syntax. Its only assumptions
are the two clauses and one displayed instance of choice. -/
theorem open_proof (l : Syntax) (c : Short Γ) (u : Var Γ F) :
    Kernel l [choice R (l.form (matrix u)),l.form (inputs u)]
      (.ex F (l.form (searches .zero))) := by
  have k : Trace [select u,inputs u] (.ex fn (searches .zero)) :=
    .mp (.mp (certificate u).add.add top.add) top
  rw [← Syntax.choice_exact]
  exact k.expand l c

end Idempotent_Ultrafilters.Higher.Lambda.Budget
