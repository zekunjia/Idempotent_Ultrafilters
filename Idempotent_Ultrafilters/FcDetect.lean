module

public import Idempotent_Ultrafilters.FcScan

/-! # Free functionals decide the bounded search signal -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Search

open Ty Term

variable {Γ : Ctx} {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

def detected (u : Var Γ F) (v : Var Γ R) := mem (.var u) (scan (.var v))

def above (x : Term Γ R) (i : Term Γ N) : Form Γ :=
  .ex N (.and (isZero (diff (.var .here) i.wk)).neg
    (isZero (x.wk.atNum (.var .here))))

def clauses (u : Var Γ F) : Form Γ :=
  let x : Term (R::Γ) R := .var .here
  let U : Term (R::Γ) F := .var (.there u)
  .and (.all R ((mem U x).or (mem U (bar x))))
    (.all R (.imp (mem U x) (.all N (above x.wk (.var .here)))))

theorem of_free (h : Proves H (free (.var u))) : Proves H (clauses u) :=
  .conj h.left h.right.right.right.left

theorem drop_middle {t : Ty} (a : Term Γ t) (i : Term Γ N) :
    (a.wk.wk (u := N)).subst (lift (plug i)) = a.wk := by
  induction a with
  | app n t f x ih jh =>
    change app n t (f.wk.wk.subst (lift (plug i))) (x.wk.wk.subst (lift (plug i))) =
      app n t f.wk x.wk
    rw [ih,jh]
  | _ => rfl

/-- Only the fourth clause of freeness is used in this projection. -/
theorem unbounded (h : Proves H (clauses u)) (x : Term Γ R)
    (hx : Proves H (mem (.var u) x)) (i : Term Γ N) :
    Proves H (above x i) := by
  have hu := h.right
  have g : Proves H (.ex N (.and (isZero (diff (.var .here) i.wk)).neg
      (isZero ((x.wk.wk.subst (lift (plug i))).atNum (.var .here))))) :=
    .spec i (.mp (.spec x hu) hx)
  rw [drop_middle] at g
  exact g

/-- The first clause supplies the complementary case. -/
theorem complement (h : Proves H (clauses u)) (x : Term Γ R)
    (hx : Proves H (mem (.var u) x).neg) : Proves H (mem (.var u) (bar x)) :=
  .mp (.spec x h.left) hx

theorem detection_elim (h : Proves H (clauses u)) (hd : Proves H (detected u v)) :
    Proves H (hasZero v) := by
  apply Proof.classical
  have he := unbounded h.add (scan (.var v)) hd.add zero (H := (hasZero v).neg::H)
  apply Proof.obtain he
  have hr : (hasZero (.there (s := N) v)).neg ∈ up ((hasZero v).neg::H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩
  have hs := never_zero (rules := .indexed) _ hr
  have hk := hs.spec (.var .here)
  exact .mp one_ne_zero (hk.sym.add.trans (.right first))

theorem detection_intro (h : Proves H (clauses u)) (i : Var Γ N)
    (hi : isZero (atNum (.var v) (.var i)) ∈ H) :
    Proves H (detected u v) := by
  apply Proof.classical
  have hc := complement (H := (detected u v).neg::H) h.add (scan (.var v)) first
  have he := unbounded h.add _ hc (.var i)
  apply Proof.obtain he
  have hr : isZero (atNum (.var (.there (s := N) v)) (.var (.there i))) ∈
      up ((detected u v).neg::H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ hi,rfl⟩
  have hs := after_zero _ _ hr
  have hk := hs.spec (.var .here)
  exact barred (x := scan (.var (.there v))) (k := .var .here)
    (.mp hk.add (.left first)) (.right first)

theorem detect_iff (h : clauses u ∈ H) (v : Var Γ R) :
    Proves H ((detected u v).iff (hasZero v)) := by
  refine .conj (.intro (detection_elim (Proof.add (.hyp h)) first)) ?_
  apply Proof.intro
  apply Proof.obtain first
  have hr : clauses (.there (s := N) u) ∈ up (hasZero v::H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ h,rfl⟩
  exact detection_intro (v := .there v) (Proof.add (.hyp hr)) .here (List.mem_cons_self ..)

/-- Numerical witnesses for the quantifier-free implication. -/
theorem total {rules : ArithmeticRules} (v : Var Γ R)
    (h : Proof false H (.imp (detected u v) (hasZero v)) rules) :
    Proof false H (.ex N (.imp (detected (.there u) (.there v))
      (isZero (atNum (.var (.there v)) (.var .here))))) rules := by
  apply Fc.split (detected u v)
  · apply Proof.obtain (.mp h.add first)
    exact .witness (.var .here) (.intro (Proof.add first))
  · exact .witness zero (.intro (explode (.mp (Proof.add first) first)))

end Idempotent_Ultrafilters.Higher.Fc.Search
