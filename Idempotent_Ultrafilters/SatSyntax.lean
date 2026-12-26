module

public import Idempotent_Ultrafilters.LambdaRanked
public import Idempotent_Ultrafilters.SatAll
public import Idempotent_Ultrafilters.LambdaDisagreement

/-!
# A sentence for compositional satisfaction

A witness is a binary type-one object. All formula, term and assignment
codes in its six clauses are quantified in the numerical sort. Each
lookup restricts the assignment to the free occurrences of its formula.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx}

namespace SatSyntax

def num : ℕ → Term Γ N
  | 0 => .zero
  | k+1 => .succ (num k)

def value (s t : Term Γ N) : Term Γ N :=
  .app (.app (.bin Internal.SatLang.termVal_pr) s) t

def write (s i m : Term Γ N) : Term Γ N :=
  .app (.app (.bin Frame.writePr) (pair s i)) m

def check (T : Term Γ R) (p s : Term Γ N) : Form Γ :=
  lookup T p (.app (.app (.bin Internal.SatLang.clip_pr) p) s)

def predTag (k : Term Γ N) : Form Γ :=
  (Form.eq k (num 2)).or (.eq (.app (.app (.bin Primrec.nat_sub) (num 6)) k) .zero)

end SatSyntax

open SatSyntax

def satisfies (B T : Term Γ R) : Form Γ :=
  let a : Term (N::N::N::Γ) N := .var (.succ (.succ .zero))
  let b : Term (N::N::N::Γ) N := .var (.succ .zero)
  let s : Term (N::N::N::Γ) N := .var .zero
  let t : Term (N::N::N::Γ) R := T.wk.wk.wk
  let x : Term (N::N::Γ) N := .var (.succ .zero)
  let y : Term (N::N::Γ) N := .var .zero
  .and (isSet T) <|
  .and (.all N (.all N (.all N ((check t (pair (num 0) (pair a b)) s).iff
    (.eq (value s a) (value s b)))))) <|
  .and (.all N (.all N (.all N ((check t (pair (num 1) (pair a b)) s).iff
    (greater (value s b) (value s a)))))) <|
  .and (.all N (.all N (.all N (.imp (predTag a) ((check t (pair a b) s).iff
    (.eq (.app B.wk.wk.wk (value s b)) .zero)))))) <|
  .and (.all N (.all N ((check T.wk.wk (pair (num 3) x) y).iff
    (check T.wk.wk x y).neg))) <|
  .and (.all N (.all N (.all N ((check t (pair (num 4) (pair a b)) s).iff
    (.and (check t a s) (check t b s)))))) <|
  .all N (.all N (.all N ((check t (pair (num 5) (pair a b)) s).iff
    (.ex N (check t.wk b.wk (write s.wk a.wk (.var .zero)))))))

def truthSets : Form [] :=
  .all R (.ex R (satisfies (.var (.succ .zero)) (.var .zero)))

namespace Chain

open Frame

variable {rules : ArithmeticRules} {C : Chain rules} {e : Assignment C.tower Γ}

theorem val_satNum (i : ℕ) : C.val e (SatSyntax.num i) = C.numeral i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [SatSyntax.num, val_succ, ih, numeral_succ]

namespace Framed

variable {indexed : Bool} (d : C.Framed indexed)

theorem val_satValue (s t : Term Γ N) :
    C.val e (SatSyntax.value s t) = d.model.tv (C.val e s) (C.val e t) := rfl

theorem val_satWrite (s i m : Term Γ N) :
    C.val e (SatSyntax.write s i m) = d.model.put (C.val e s) (C.val e i) (C.val e m) := rfl

theorem holds_satCheck (T : Term Γ R) (p s : Term Γ N) :
    C.Holds e (check T p s) ↔ d.model.satAt (C.val e T) (C.val e p) (C.val e s) :=
  d.holds_lookup _ _ _

theorem holds_predTag (k : Term Γ N) :
    C.Holds e (predTag k) ↔ C.val e k = C.numeral 2 ∨ d.model.LE (C.numeral 6) (C.val e k) := by
  rw [predTag, holds_or, holds_eq, holds_eq, val_app, val_app, val_satNum, val_satNum]
  rfl

theorem holds_satisfies (B T : Term Γ R) :
    C.Holds e (satisfies B T) ↔ d.model.Bits (C.val e T) ∧
      d.model.Clauses (fun n => apply C (C.val e B) n = C.zero) (C.val e T) := by
  rw [satisfies, holds_and, d.holds_isSet, clauses_iff]
  simp only [holds_and]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ ?_)))))
  · rw [(embed_surjective C N).forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_eq,d.val_pair,val_satNum,d.val_satValue,val_wk]
    rfl
  · rw [(embed_surjective C N).forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,greater,holds_neg,holds_eq,d.val_pair,val_satNum,
      val_app,d.val_satValue,val_wk]
    rfl
  · rw [(embed_surjective C N).forall₃]
    simp only [holds_all,holds_imp,d.holds_predTag,holds_iff,d.holds_satCheck,holds_eq,d.val_pair,
      val_app,d.val_satValue,val_wk]
    rfl
  · rw [(embed_surjective C N).forall₂]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_neg,d.val_pair,val_satNum,val_wk]
    rfl
  · rw [(embed_surjective C N).forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_and,d.val_pair,val_satNum,val_wk]
    rfl
  · rw [(embed_surjective C N).forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_ex,d.val_pair,val_satNum,d.val_satWrite,
      val_wk,(embed_surjective C N).exists]
    rfl

theorem holds_truthSets {e : Assignment C.tower []} : C.Holds e truthSets ↔ d.model.SatAll := by
  rw [truthSets, holds_all, SatAll, (embed_surjective C R).forall]
  apply forall_congr'
  intro b
  rw [holds_ex, HasSat, (embed_surjective C R).exists]
  apply exists_congr
  intro t
  exact d.holds_satisfies _ _

end Framed

section

variable {C : Chain} {e : Assignment C.tower Γ}

theorem val_satValue (s t : Term Γ N) :
    C.val e (SatSyntax.value s t) = C.frame.tv (C.val e s) (C.val e t) :=
  C.indexedFrame.val_satValue _ _

theorem val_satWrite (s i m : Term Γ N) :
    C.val e (SatSyntax.write s i m) = C.frame.put (C.val e s) (C.val e i) (C.val e m) :=
  C.indexedFrame.val_satWrite _ _ _

theorem holds_satCheck (T : Term Γ R) (p s : Term Γ N) :
    C.Holds e (check T p s) ↔ C.frame.satAt (C.val e T) (C.val e p) (C.val e s) :=
  C.indexedFrame.holds_satCheck _ _ _

theorem holds_predTag (k : Term Γ N) :
    C.Holds e (predTag k) ↔ C.val e k = C.numeral 2 ∨ C.frame.LE (C.numeral 6) (C.val e k) :=
  C.indexedFrame.holds_predTag _

theorem holds_satisfies (B T : Term Γ R) :
    C.Holds e (satisfies B T) ↔ C.frame.Bits (C.val e T) ∧
      C.frame.Clauses (fun n => apply C (C.val e B) n = C.zero) (C.val e T) :=
  C.indexedFrame.holds_satisfies B T

theorem holds_truthSets {e : Assignment C.tower []} : C.Holds e truthSets ↔ C.frame.SatAll :=
  C.indexedFrame.holds_truthSets

end

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
