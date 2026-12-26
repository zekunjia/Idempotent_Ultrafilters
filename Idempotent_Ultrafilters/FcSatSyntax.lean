module

public import Idempotent_Ultrafilters.FcSatSyntaxBase
public import Idempotent_Ultrafilters.FcDisagreement
public import Idempotent_Ultrafilters.SatAll

/-!
# A compositional truth sentence in the typed combinator calculus

The table is binary, and every lookup trims the assignment to the
variables occurring free in the queried formula. This is a single
sentence with six clauses over internally quantified numerical codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Lambda.Henkin (Frame)

variable {Γ : Ctx}

namespace SatSyntax

def value (s t : Term Γ N) : Term Γ N :=
  test₂ _ Internal.SatLang.termVal_pr s t

def write (s i m : Term Γ N) : Term Γ N :=
  test₂ _ Frame.writePr (pair s i) m

def check (T : Term Γ R) (p s : Term Γ N) : Form Γ :=
  lookup T p (test₂ _ Internal.SatLang.clip_pr p s)

def predTag (k : Term Γ N) : Form Γ :=
  (Form.eq k (.num 2)).or (isZero (test₂ Nat.sub Primrec.nat_sub (.num 6) k))

def less (a b : Term Γ N) : Form Γ :=
  (isZero (test₂ Nat.sub Primrec.nat_sub b a)).neg

end SatSyntax

open SatSyntax

def satisfies (B T : Term Γ R) : Form Γ :=
  let a : Term (N::N::N::Γ) N := .var (.there (.there .here))
  let b : Term (N::N::N::Γ) N := .var (.there .here)
  let s : Term (N::N::N::Γ) N := .var .here
  let t : Term (N::N::N::Γ) R := T.wk.wk.wk
  let x : Term (N::N::Γ) N := .var (.there .here)
  let y : Term (N::N::Γ) N := .var .here
  .and (bit T) <|
  .and (.all N (.all N (.all N ((check t (pair (.num 0) (pair a b)) s).iff
    (.eq (value s a) (value s b)))))) <|
  .and (.all N (.all N (.all N ((check t (pair (.num 1) (pair a b)) s).iff
    (less (value s a) (value s b)))))) <|
  .and (.all N (.all N (.all N (.imp (predTag a) ((check t (pair a b) s).iff
    (isZero (B.wk.wk.wk.atNum (value s b)))))))) <|
  .and (.all N (.all N ((check T.wk.wk (pair (.num 3) x) y).iff
    (check T.wk.wk x y).neg))) <|
  .and (.all N (.all N (.all N ((check t (pair (.num 4) (pair a b)) s).iff
    (.and (check t a s) (check t b s)))))) <|
  .all N (.all N (.all N ((check t (pair (.num 5) (pair a b)) s).iff
    (.ex N (check t.wk b.wk (write s.wk a.wk (.var .here)))))))

def truthSets : Form [] :=
  .all R (.ex R (satisfies (.var (.there .here)) (.var .here)))

namespace Henkin.Chain

namespace Framed

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (d : C.Framed indexed)

theorem val_satValue (s t : Term Γ N) :
    C.val e (value s t) = d.model.tv (C.val e s) (C.val e t) := rfl

theorem val_satWrite (s i m : Term Γ N) :
    C.val e (write s i m) = d.model.put (C.val e s) (C.val e i) (C.val e m) := rfl

theorem holds_satCheck (T : Term Γ R) (p s : Term Γ N) :
    C.Holds e (check T p s) ↔ d.model.satAt (C.val e T) (C.val e p) (C.val e s) :=
  d.holds_lookup _ _ _

theorem holds_predTag (k : Term Γ N) :
    C.Holds e (predTag k) ↔ C.val e k = d.model.numeral 2 ∨
      d.model.LE (d.model.numeral 6) (C.val e k) := by
  rw [predTag,holds_or,holds_eq,holds_isZero,d.val_satNum]
  apply or_congr Iff.rfl
  change C.binary Primrec.nat_sub (C.numeral 6) (C.val e k) = C.zero ↔ _
  rw [show d.model.numeral 6 = C.numeral 6 from C.calc_num _ 6]
  rfl

theorem holds_less (a b : Term Γ N) :
    C.Holds e (less a b) ↔ d.model.LT (C.val e a) (C.val e b) :=
  holds_neg.trans (not_congr (holds_isZero _ _))

theorem val_atNum (x : Term Γ R) (n : Term Γ N) :
    C.val e (x.atNum n) = d.model.read (C.val e x) (C.val e n) := rfl

theorem numbers :
    @Function.Surjective (Thread C.tower N) d.model.Num (embed C) :=
  embed_surjective C _

theorem reals :
    @Function.Surjective (Thread C.tower R) d.model.Real (embed C) :=
  embed_surjective C _

theorem holds_satisfies (B T : Term Γ R) :
    C.Holds e (satisfies B T) ↔ d.model.Bits (C.val e T) ∧
      d.model.Clauses (fun n => apply C 0 N (C.val e B) n = C.zero) (C.val e T) := by
  rw [satisfies,holds_and,holds_bit_raw]
  erw [Frame.clauses_iff]
  simp only [holds_and]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ ?_)))))
  · rw [d.numbers.forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_eq,d.val_pair,d.val_satNum,d.val_satValue,val_wk]
    rfl
  · rw [d.numbers.forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,d.holds_less,d.val_pair,d.val_satNum,d.val_satValue,val_wk]
    rfl
  · rw [d.numbers.forall₃]
    simp only [holds_all,holds_imp,d.holds_predTag,holds_iff,d.holds_satCheck,holds_isZero,d.val_pair,
      d.val_atNum,d.val_satValue,val_wk]
    rfl
  · rw [d.numbers.forall₂]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_neg,d.val_pair,d.val_satNum,val_wk]
    rfl
  · rw [d.numbers.forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_and,d.val_pair,d.val_satNum,val_wk]
    rfl
  · rw [d.numbers.forall₃]
    simp only [holds_all,holds_iff,d.holds_satCheck,holds_ex,d.val_pair,d.val_satNum,d.val_satWrite,
      val_wk,d.numbers.exists]
    rfl

theorem holds_truthSets {e : Assignment C.tower []} :
    C.Holds e truthSets ↔ d.model.SatAll := by
  rw [truthSets,holds_all,Frame.SatAll,d.reals.forall]
  apply forall_congr'
  intro b
  rw [holds_ex,Frame.HasSat,d.reals.exists]
  apply exists_congr
  intro t
  exact d.holds_satisfies _ _

end Framed

variable {C : Chain} {e : Assignment C.tower Γ}

theorem holds_less (a b : Term Γ N) :
    C.Holds e (less a b) ↔ C.frame.LT (C.val e a) (C.val e b) :=
  C.indexedFrame.holds_less a b

theorem val_atNum (x : Term Γ R) (n : Term Γ N) :
    C.val e (x.atNum n) = C.frame.read (C.val e x) (C.val e n) :=
  C.indexedFrame.val_atNum x n

theorem numbers (C : Chain) :
    @Function.Surjective (Thread C.tower N) C.frame.Num (embed C) :=
  C.indexedFrame.numbers

theorem reals (C : Chain) :
    @Function.Surjective (Thread C.tower R) C.frame.Real (embed C) :=
  C.indexedFrame.reals

theorem holds_satisfies (B T : Term Γ R) :
    C.Holds e (satisfies B T) ↔ C.frame.Bits (C.val e T) ∧
      C.frame.Clauses (fun n => apply C 0 N (C.val e B) n = C.zero) (C.val e T) :=
  C.indexedFrame.holds_satisfies B T

theorem holds_truthSets {e : Assignment C.tower []} :
    C.Holds e truthSets ↔ C.frame.SatAll :=
  C.indexedFrame.holds_truthSets

end Henkin.Chain

end Idempotent_Ultrafilters.Higher.Fc
