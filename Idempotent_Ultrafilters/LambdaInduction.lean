module

public import Idempotent_Ultrafilters.LambdaScheme

/-!
# Numerical induction from a search operator

A numerical predicate can have parameters of any finite type. Induction
is applied only to the single equation testing its compiled real.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ : Ctx} {H : List (Form Γ)}

theorem Form.inst_next (p : Form (N :: Γ)) :
    (p.subst (Subst.lift (fun v => .var (Var.succ (τ := N) v)))).inst
      (.succ (.var .zero)) = p.subst advance := by
  rw [inst,subst_subst]
  congr 1
  funext _ v
  cases v <;> rfl

variable {rules : ArithmeticRules}

private theorem at_current {p : Form (N :: Γ)} (hp : Form.all N p ∈ H) :
    Proof false (up H N) p rules := by
  have d : Proof false (up H N)
      (.all N (p.subst (Subst.lift (fun v => .var (Var.succ (τ := N) v))))) rules :=
    .hyp (List.mem_map.mpr ⟨_,hp,rfl⟩)
  have e := d.spec (.var .zero)
  rwa [Form.inst_up] at e

private theorem at_next {p : Form (N :: Γ)} (hp : Form.all N p ∈ H) :
    Proof false (up H N) (p.subst advance) rules := by
  have d : Proof false (up H N)
      (.all N (p.subst (Subst.lift (fun v => .var (Var.succ (τ := N) v))))) rules :=
    .hyp (List.mem_map.mpr ⟨_,hp,rfl⟩)
  have e := d.spec (.succ (.var .zero))
  rwa [Form.inst_next] at e

private theorem propagate {p q : Form (N :: Γ)} (hq : QF q)
    (he : Form.all N (q.iff p) ∈ H) (hz : Proof false H (p.inst .zero) rules)
    (hs : Form.all N (.imp p (p.subst advance)) ∈ H) : Proof false H (.all N p) rules := by
  have d : Proof false H (.all N q) rules := by
    apply Proof.induction q (.inr hq)
    · exact .mp ((Proof.hyp (full := false) (rules := rules) he).spec .zero).right hz
    · have now := (at_current (rules := rules) he).left
      have later := (at_next (rules := rules) he).right
      exact .mp later.add (.mp (at_current hs).add (.mp now.add first))
  have goal : Proof false (Form.all N q :: H) (.all N p) rules := by
    apply Proof.gen
    exact .mp (at_current (List.mem_cons_of_mem _ he)).left (at_current (List.mem_cons_self ..))
  exact .mp (.intro goal) d

theorem induction_from_test {p q : Form (N :: Γ)} (hq : QF q)
    (he : Proof false H (.all N (q.iff p)) rules) (hz : Proof false H (p.inst .zero) rules)
    (hs : Proof false H (.all N (.imp p (p.subst advance))) rules) : Proof false H (.all N p) rules := by
  apply Proof.mp _ hs
  apply Proof.intro
  apply Proof.mp _ he.add
  apply Proof.intro
  exact propagate hq (List.mem_cons_self ..) hz.add.add
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem numerical_induction {m : Var Γ F} (hm : Search.searches m ∈ H)
    (p : Form (N :: Γ)) (hp : Numerical p) (hz : Proves H (p.inst .zero))
    (hs : Proves H (.all N (.imp p (p.subst advance)))) : Proves H (.all N p) :=
  induction_from_test (.eq _ _) (realWith_correct hm p hp) hz hs

theorem insertAt_advance (τ : Ty) (p : Form (N :: Γ)) :
    insertAt τ (p.subst advance) = (insertAt τ p).subst advance := by
  unfold insertAt
  rw [Form.subst_subst,Form.subst_subst]
  congr 1
  funext _ v
  cases v <;> rfl

def inductionScheme (p : Form (N :: Γ)) : Form Γ :=
  .imp (p.inst .zero) (.imp (.all N (.imp p (p.subst advance))) (.all N p))

theorem inductionScheme_wk (p : Form (N :: Γ)) (τ : Ty) :
    (inductionScheme p).wk (τ := τ) = inductionScheme (insertAt τ p) := by
  change Form.imp ((p.inst .zero).wk (τ := τ))
    (.imp (.all N (.imp (insertAt τ p) (insertAt τ (p.subst advance))))
      (.all N (insertAt τ p))) = _
  rw [insertAt_advance,Form.inst_wk]
  rfl

theorem induction_of_search (he : Proves H (.ex F (Search.searches .zero)))
    (p : Form (N :: Γ)) (hp : Numerical p) : Proves H (inductionScheme p) := by
  apply Proof.obtain he
  rw [inductionScheme_wk]
  apply Proof.intro
  apply Proof.intro
  exact numerical_induction (m := .zero)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (insertAt F p) (hp.subst _) (Proof.add first) first

theorem free_induction {u : Var Γ F} (hu : Proves H (free (.var u)))
    (p : Form (N :: Γ)) (hp : Numerical p) (hz : Proves H (p.inst .zero))
    (hs : Proves H (.all N (.imp p (p.subst advance)))) : Proves H (.all N p) :=
  .mp (.mp (induction_of_search (free_search hu) p hp) hz) hs

end Idempotent_Ultrafilters.Higher.Lambda
