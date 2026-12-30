module

public import Idempotent_Ultrafilters.FcTupleSuite
public import Idempotent_Ultrafilters.LambdaBaireUnion
public import Idempotent_Ultrafilters.LambdaMeeting

/-! # Single open sets, dense requirements and the absence of a two-sided code -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak

open Chain
open Lambda.Henkin (Frame)
open Lambda.Henkin.Tables

variable {Γ : Ctx} {C : Chain .elementary} (v : C.Framed false) (e : Assignment C.tower Γ)

def inside (t : Term Γ R) (p : Term Γ N) : Form Γ := isZero (t.atNum p)

def upward (t : Term Γ R) : Form Γ :=
  let p : Term (N::N::Γ) N := .var (.there .here)
  let q : Term (N::N::Γ) N := .var .here
  .all N (.all N ((initial p q).imp ((inside t.wk.wk p).imp (inside t.wk.wk q))))

def cover (a b : Term Γ R) : Form Γ :=
  let p : Term (N::N::Γ) N := .var (.there .here)
  let q : Term (N::N::Γ) N := .var .here
  .all N (.ex N ((initial p q).and ((inside a.wk.wk q).or (inside b.wk.wk q))))

def exclusive (a b : Term Γ R) : Form Γ :=
  .all N ((inside a.wk (.var .here)).imp (inside b.wk (.var .here)).neg)

def visits (x a : Term Γ R) : Form Γ :=
  .ex N ((VarTree.wordAt x.wk (.var .here)).and (inside a.wk (.var .here)))

def meets (x d : Term Γ R) : Form Γ := .all N (hits x.wk d.wk (.var .here))

def requirements (d : Term Γ R) : Form Γ := (upwards d).and (dense d d)

def sign (t : v.model.Real) (p : v.model.Num) : Prop := v.model.read t p = v.model.zero

include v

theorem holds_inside (t : Term Γ R) (p : Term Γ N) :
    C.Holds e (inside t p) ↔ sign v (C.val e t) (C.val e p) :=
  holds_isZero e (t.atNum p)

theorem holds_upward (t : Term Γ R) :
    C.Holds e (upward t) ↔ v.model.Up (sign v (C.val e t)) := by
  erw [upward,holds_all,Frame.Up,v.numbers.forall]
  apply forall_congr'
  intro p
  erw [holds_all,v.numbers.forall]
  apply forall_congr'
  intro q
  simp only [holds_imp,holds_initial v,holds_inside v,val_wk]
  rfl

theorem holds_cover (a b : Term Γ R) : C.Holds e (cover a b) ↔
    v.model.Dense fun q => sign v (C.val e a) q ∨ sign v (C.val e b) q := by
  erw [cover,holds_all,Frame.Dense,v.numbers.forall]
  apply forall_congr'
  intro p
  erw [holds_ex,v.numbers.exists]
  apply exists_congr
  intro q
  simp only [holds_and,holds_or,holds_initial v,holds_inside v,val_wk]
  rfl

theorem holds_exclusive (a b : Term Γ R) : C.Holds e (exclusive a b) ↔
    ∀ p, sign v (C.val e a) p → ¬ sign v (C.val e b) p := by
  erw [exclusive,holds_all,v.numbers.forall]
  apply forall_congr'
  intro p
  simp only [holds_imp,holds_neg,holds_inside v,val_wk]
  rfl

theorem holds_visits (x a : Term Γ R) :
    C.Holds e (visits x a) ↔ v.model.Hits (C.val e x) (sign v (C.val e a)) := by
  erw [visits,holds_ex,Frame.Hits,v.numbers.exists]
  apply exists_congr
  intro p
  simp only [holds_and,VarTree.holds_wordAt_in v,holds_inside v,val_wk]
  rfl

theorem holds_meets (x d : Term Γ R) : C.Holds e (meets x d) ↔
    ∀ i, v.model.Hits (C.val e x) (v.model.column (C.val e d) i) := by
  erw [meets,holds_all,v.numbers.forall]
  apply forall_congr'
  intro i
  rw [holds_hits v,val_wk,val_wk]
  rfl

theorem holds_requirements (d : Term Γ R) : C.Holds e (requirements d) ↔
    (∀ i, v.model.Up (v.model.column (C.val e d) i)) ∧
    ∀ i, v.model.Dense (v.model.column (C.val e d) i) := by
  simp only [requirements,holds_and,holds_upwards v,holds_dense v,or_self]

def meeting : Form [] :=
  let x : Term [R,N,R] R := .var .here
  let a : Term [R,N,R] N := .var (.there .here)
  let d : Term [R,N,R] R := .var (.there (.there .here))
  .all R ((requirements (.var .here)).imp
    (.all N (.ex R ((bit x).and ((VarTree.wordAt x a).and (meets x d))))))

theorem holds_meeting (u : v.model.Projects) : C.Holds C.emptyAssignment meeting := by
  rw [meeting,holds_all]
  intro d
  rw [holds_imp,holds_requirements v,holds_all]
  rintro ⟨up,den⟩ a
  obtain ⟨X,bits,along,hits⟩ := Frame.meet u (embed C a)
    (Frame.Numeric.column (embed C d) Frame.Poly.last.wk Frame.Poly.last) up den
  obtain ⟨x,rfl⟩ := v.reals X
  rw [holds_ex]
  refine ⟨x,?_⟩
  simp only [holds_and,v.holds_bit,VarTree.holds_wordAt_in v,holds_meets v]
  exact ⟨bits,along,hits⟩

def code (u : Term Γ F) (a b d : Term Γ R) : Form Γ :=
  let x : Term (R::Γ) R := .var .here
  (upward a).and <| (upward b).and <| (cover a b).and <| (requirements d).and <|
    .all R ((bit x).imp <| (meets x d.wk).imp <|
      ((visits x a.wk).imp (mem u.wk x)).and ((visits x b.wk).imp (mem u.wk x).neg))

/-- Neither disjointness nor a decision on every generic input is imposed. -/
def noCode : Form [] :=
  let u : Term [R,R,R,F] F := .var (.there (.there (.there .here)))
  let a : Term [R,R,R,F] R := .var (.there (.there .here))
  let b : Term [R,R,R,F] R := .var (.there .here)
  .all F ((free (.var .here)).imp (.all R (.all R (.all R (code u a b (.var .here)).neg))))

theorem holds_noCode (h : v.model.Projects) : C.Holds C.emptyAssignment noCode := by
  rw [noCode,holds_all]
  intro u
  rw [holds_imp,holds_all]
  intro f a
  have uf : v.model.Free (embed C u) := ⟨h,(v.tests (free_of_holds f)).opposite⟩
  rw [holds_all]
  intro b
  rw [holds_all]
  intro d
  rw [holds_neg,code]
  simp only [holds_and,holds_upward v,holds_cover v,holds_requirements v,holds_all]
  rintro ⟨ua,ub,dense,⟨ud,dd⟩,ok⟩
  apply uf.no_baire false
  refine ⟨fun _ => sign v (embed C a),fun _ => sign v (embed C b),v.model.column (embed C d),
    Frame.Numeric.zero (Frame.Poly.read _ Frame.Poly.last),
    Frame.Numeric.zero (Frame.Poly.read _ Frame.Poly.last),
    Frame.Numeric.column _ Frame.Poly.last.wk Frame.Poly.last,fun _ => ua,fun _ => ub,ud,
    fun _ => dense,(fun e => nomatch e),dd,?_⟩
  intro X bits hit _
  obtain ⟨x,rfl⟩ := v.reals X
  specialize ok x
  simp only [holds_imp,holds_and,holds_neg,v.holds_bit,holds_meets v,holds_visits v,holds_mem,
    val_wk] at ok
  exact ok bits hit

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak
