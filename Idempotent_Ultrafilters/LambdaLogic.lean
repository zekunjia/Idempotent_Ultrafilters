module

public import Idempotent_Ultrafilters.LambdaRules

/-! # Deduction of equivalences under connectives and binders -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ : Ctx} {H : List (Form Γ)} {p q r s : Form Γ} {t : Ty}
variable {rules : ArithmeticRules}

theorem Proof.chain (h : Proof false H (p.iff q) rules) (g : Proof false H (q.iff r) rules) :
    Proof false H (p.iff r) rules :=
  .conj (.intro (.mp g.left.add (.mp h.left.add first)))
    (.intro (.mp h.right.add (.mp g.right.add first)))

theorem Proof.impIff (h : Proof false H (p.iff q) rules) (g : Proof false H (r.iff s) rules) :
    Proof false H ((Form.imp p r).iff (.imp q s)) rules :=
  .conj (.intro (.intro (.mp g.left.add.add (.mp (Proof.add first) (.mp h.right.add.add first)))))
    (.intro (.intro (.mp g.right.add.add (.mp (Proof.add first) (.mp h.left.add.add first)))))

theorem Proof.andIff (h : Proof false H (p.iff q) rules) (g : Proof false H (r.iff s) rules) :
    Proof false H ((Form.and p r).iff (.and q s)) rules :=
  .conj (.intro (.conj (.mp h.left.add (.left first)) (.mp g.left.add (.right first))))
    (.intro (.conj (.mp h.right.add (.left first)) (.mp g.right.add (.right first))))

theorem Proof.negIff (h : Proof false H (p.iff q) rules) :
    Proof false H (p.neg.iff q.neg) rules :=
  h.impIff (r := .bot) (s := .bot) (.conj (.intro first) (.intro first))

/-- After weakening underneath a binder, the new free variable
recovers the original matrix upon instantiation. -/
theorem Form.inst_up (p : Form (t::Γ)) :
    (p.subst (Subst.lift (fun v => .var (Var.succ (τ := t) v)))).inst (.var .zero) = p := by
  rw [inst,subst_subst]
  conv => rhs; rw [← p.subst_id]
  congr 1
  funext _ v
  cases v <;> rfl

theorem Proof.exImp {p q : Form (t::Γ)} (h : Proof false (up H t) (.imp p q) rules) :
    Proof false H (.imp (.ex t p) (.ex t q)) rules := by
  apply Proof.intro
  apply Proof.obtain first
  change Proof false (p::(Form.ex t p).wk::up H t)
    (.ex t (q.subst (Subst.lift (fun v => .var (Var.succ (τ := t) v))))) rules
  apply Proof.witness (.var .zero)
  rw [Form.inst_up]
  exact .mp h.add.add first

theorem Proof.exIff {p q : Form (t::Γ)} (h : Proof false (up H t) (p.iff q) rules) :
    Proof false H ((Form.ex t p).iff (.ex t q)) rules :=
  .conj (Proof.exImp h.left) (Proof.exImp h.right)

theorem Proof.notEx {p : Form (t::Γ)} :
    Proof false H ((Form.ex t p.neg).neg.iff (.all t p)) rules := by
  apply Proof.conj
  · apply Proof.intro
    apply Proof.gen
    apply Proof.classical
    change Proof false (p.neg::(Form.ex t p.neg).wk.neg::up H t) .bot rules
    apply Proof.mp (Proof.add first)
    change Proof false _ (.ex t (p.neg.subst (Subst.lift
      (fun v => .var (Var.succ (τ := t) v))))) rules
    apply Proof.witness (.var .zero)
    rw [Form.inst_up]
    exact first
  · apply Proof.intro
    apply Proof.intro
    apply Proof.obtain first
    change Proof false (p.neg::(Form.ex t p.neg).wk::(Form.all t p).wk::up H t) .bot rules
    apply Proof.mp first
    have a : Proof false (p.neg::(Form.ex t p.neg).wk::(Form.all t p).wk::up H t)
        (.all t (p.subst (Subst.lift (fun v => .var (Var.succ (τ := t) v))))) rules :=
      (Proof.add first).add
    have b := a.spec (.var .zero)
    rwa [Form.inst_up] at b

end Idempotent_Ultrafilters.Higher.Lambda
