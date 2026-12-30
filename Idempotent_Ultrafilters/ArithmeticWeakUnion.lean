module

public import Idempotent_Ultrafilters.ArithmeticWeakSigns

/-! # Forming positive unions and negative dense-below sets in the elementary calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak

open Chain
open Lambda.Henkin (Frame)
open Lambda.Henkin.Tables

variable {Γ : Ctx} {C : Chain .elementary} (v : C.Framed false) (e : Assignment C.tower Γ)

def positive (a p : Term Γ R) : Form Γ :=
  .all N ((inside a.wk (.var .here)).iff
    (.ex N (lookup p.wk.wk (.var .here) (.var (.there .here)))))

def below (n : Term Γ R) (i w : Term Γ N) : Form Γ :=
  let q : Term (N::Γ) N := .var .here
  let r : Term (N::N::Γ) N := .var .here
  .all N ((initial w.wk q).imp (.ex N ((initial q.wk r).and (lookup n.wk.wk i.wk.wk r))))

def negative (b n : Term Γ R) : Form Γ :=
  .all N ((inside b.wk (.var .here)).iff
    (.all N (below n.wk.wk (.var .here) (.var (.there .here)))))

def decisions (x p n : Term Γ R) : Form Γ :=
  .all N ((hits x.wk p.wk (.var .here)).or (hits x.wk n.wk (.var .here)))

def excludes (x p n : Term Γ R) : Form Γ :=
  .all N ((hits x.wk n.wk (.var .here)).and (hits x.wk p.wk (.var .here)).neg)

/-- The two output sets are actual binary reals, with exact membership
conditions and the pointwise implication for every simultaneous decision. -/
def step : Form [] :=
  let p : Term [R,R] R := .var (.there .here)
  let n : Term [R,R] R := .var .here
  let a : Term [R,R,R,R] R := .var (.there .here)
  let b : Term [R,R,R,R] R := .var .here
  let x : Term [R,R,R,R,R] R := .var .here
  .all R <| .all R <|
    (upwards p).imp <| (upwards n).imp <| (separate p n).imp <| (dense p n).imp <|
    .ex R <| .ex R <|
    (bit a).and <| (bit b).and <| (positive a p.wk.wk).and <| (negative b n.wk.wk).and <|
    (upward a).and <| (upward b).and <| (exclusive a b).and <| (cover a b).and <|
    .all R <| (visits x b.wk).imp <| (decisions x p.wk.wk.wk n.wk.wk.wk).imp
      (excludes x p.wk.wk.wk n.wk.wk.wk)

include v

theorem holds_positive (a p : Term Γ R) : C.Holds e (positive a p) ↔
    sign v (C.val e a) = Frame.PosUnion (v.model.column (C.val e p)) := by
  rw [positive,holds_all,funext_iff]
  erw [v.numbers.forall]
  apply forall_congr'
  intro w
  rw [holds_iff,holds_inside v,val_wk,holds_ex]
  unfold Frame.PosUnion
  rw [eq_iff_iff]
  erw [v.numbers.exists]
  apply iff_congr Iff.rfl
  apply exists_congr
  intro i
  rw [v.holds_lookup,val_wk,val_wk]
  rfl

theorem holds_below (n : Term Γ R) (i w : Term Γ N) : C.Holds e (below n i w) ↔
    v.model.DenseBelow (v.model.column (C.val e n) (C.val e i)) (C.val e w) := by
  erw [below,holds_all,Frame.DenseBelow,v.numbers.forall]
  apply forall_congr'
  intro q
  rw [holds_imp,holds_initial v,val_wk,holds_ex]
  erw [v.numbers.exists]
  apply imp_congr Iff.rfl
  apply exists_congr
  intro r
  simp only [holds_and,holds_initial v,v.holds_lookup,val_wk]
  rfl

theorem holds_negative (b n : Term Γ R) : C.Holds e (negative b n) ↔
    sign v (C.val e b) = v.model.NegUnion (v.model.column (C.val e n)) := by
  rw [negative,holds_all,funext_iff]
  erw [v.numbers.forall]
  apply forall_congr'
  intro w
  rw [holds_iff,holds_inside v,val_wk,holds_all]
  unfold Frame.NegUnion
  rw [eq_iff_iff]
  erw [v.numbers.forall]
  apply iff_congr Iff.rfl
  apply forall_congr'
  intro i
  rw [holds_below v,val_wk,val_wk]
  rfl

theorem holds_decisions (x p n : Term Γ R) : C.Holds e (decisions x p n) ↔
    ∀ i, v.model.Hits (C.val e x) fun w =>
      v.model.column (C.val e p) i w ∨ v.model.column (C.val e n) i w := by
  erw [decisions,holds_all,v.numbers.forall]
  apply forall_congr'
  intro i
  simp only [holds_or,holds_hits v,val_wk,Frame.Hits,and_or_left,exists_or]
  rfl

theorem holds_excludes (x p n : Term Γ R) : C.Holds e (excludes x p n) ↔
    ∀ i, v.model.Hits (C.val e x) (v.model.column (C.val e n) i) ∧
      ¬ v.model.Hits (C.val e x) (v.model.column (C.val e p) i) := by
  erw [excludes,holds_all,v.numbers.forall]
  apply forall_congr'
  intro i
  simp only [holds_and,holds_neg,holds_hits v,val_wk]
  rfl

theorem sign_real {P : v.model.Num → Prop} (d : Frame.Binary v.model (fun _ => P)) :
    ∃ a : Thread C.tower R, v.model.Bits (embed C a) ∧ sign v (embed C a) = P := by
  obtain ⟨A,b,h⟩ := Frame.Numeric.bits (P := P) (d.on Frame.Poly.last Frame.Poly.last)
  obtain ⟨a,rfl⟩ := v.reals A
  exact ⟨a,b,funext fun w => propext (h w)⟩

theorem holds_step (u : v.model.Projects) : C.Holds C.emptyAssignment step := by
  rw [step,holds_all]
  intro p
  rw [holds_all]
  intro n
  simp only [holds_imp,holds_upwards v,holds_separate v,holds_dense v]
  intro hp _ dis den
  obtain ⟨a,b⟩ := Frame.union_tests u
    (Frame.Numeric.column (embed C p) Frame.Poly.last.wk Frame.Poly.last) hp den dis
  obtain ⟨s,bs,hs⟩ := sign_real v a
  obtain ⟨t,bt,ht⟩ := sign_real v b
  obtain ⟨ps,nt,k,d,g⟩ := Frame.baire_union hp den dis
  refine holds_ex.mpr ⟨s,holds_ex.mpr ⟨t,?_⟩⟩
  simp only [holds_and,v.holds_bit,holds_positive v,holds_negative v,holds_upward v,
    holds_exclusive v,holds_cover v,holds_all,holds_imp,holds_visits v,holds_decisions v,
    holds_excludes v,val_wk]
  refine ⟨bs,bt,hs,ht,?_,?_,?_,?_,?_⟩
  · exact hs.symm ▸ ps
  · exact ht.symm ▸ nt
  · exact hs.symm ▸ ht.symm ▸ k
  · exact hs.symm ▸ ht.symm ▸ d
  · intro x hit dec
    exact g (embed C x) (ht ▸ hit) dec

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak
