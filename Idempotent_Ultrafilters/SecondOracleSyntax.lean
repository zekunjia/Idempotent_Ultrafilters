module

public import Idempotent_Ultrafilters.SecondOraclePair
public import Idempotent_Ultrafilters.SecondSentences

/-! # Two-sorted sentences for jumps at zero and at program/input pairs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Oracle

open Lambda.Henkin Internal.Jump.Verification Sentence

/-- Substitution of one argument for every number register of a pure expression. -/
def plug (x : Term) : Lambda.Pure → Term
  | .var _ => x
  | .zero => .zero
  | .succ p => .succ (plug x p)
  | .prim h p => .un h (plug x p)
  | .bin h p q => .bin h (plug x p) (plug x q)

variable (S : System)

theorem eval_plug (v : List S.Num) (x : Term) (p : Lambda.Pure) :
    (plug x p).eval S v = S.carrier.calc (fun _ => x.eval S v) p := by
  induction p <;> simp only [plug,Term.eval,Carrier.calc, *] <;> rfl

theorem eval_num (v : List S.Num) (n : ℕ) :
    (numeral n).eval S v = S.num n := by
  induction n <;> simp only [numeral,System.num,Term.eval, *]

def fixedStep : Form :=
  let z := Term.var 0
  let r := Term.var 1
  let guard := Form.ex (.ex (.eq (.var 2) (.bin Frame.indexNat_pr (.var 1) (.var 0))))
  (guard.imp (oracle step r z)).both
    (guard.neg.imp (oracle step r (.bin Frame.indexNat_pr z .zero)))

noncomputable def pairedStep : Form :=
  let input := fun i => Term.un (Primrec.fst.comp Primrec.unpair) (.var i)
  let code := Term.un (Primrec.snd.comp Primrec.unpair) (.var 0)
  let guard := Form.eq code (numeral Frame.pairedMachine.code)
  let trace := plug (pair (input 1) (.var 0)) Frame.pairedTerm
  (guard.imp (.ex (oracle traceTest (.var 2) trace))).both
    (guard.neg.imp (oracle step (.var 1) (.bin Frame.indexNat_pr code (input 0))))

def towerWith (p : Form) :=
  let r := Term.var 1
  let z := Term.var 0
  let first := (Form.mem (pair .zero z) 0).iff (.mem z 1)
  first.all.both (((Form.mem (pair (.succ r) z) 0).iff p).all.all)

def fixedOmega := (towerWith fixedStep).setEx.setAll
noncomputable def pairedOmega := (towerWith pairedStep).setEx.setAll

abbrev Rule := Set S.Num → S.Num → Prop

def fixed (Y : Set S.Num) (e : S.Num) :=
  let guard := ∃ c a, e = S.bin Frame.indexNat_pr c a
  (guard → S.oracle Y step e) ∧ (¬ guard → S.oracle Y step (S.bin Frame.indexNat_pr e S.zero))

def paired (Y : Set S.Num) (z : S.Num) :=
  let c := S.num Frame.pairedMachine.code
  (S.right z = c → ∃ w, S.oracle Y traceTest
    (S.carrier.calc (fun _ => S.pair (S.left z) w) Frame.pairedTerm)) ∧
  (S.right z ≠ c → S.oracle Y step (S.bin Frame.indexNat_pr (S.right z) (S.left z)))

def Columns (F : Rule S) (B T : Set S.Num) :=
  (∀ z, S.pair S.zero z ∈ T ↔ z ∈ B) ∧
    ∀ r z, S.pair (S.succ r) z ∈ T ↔ F {i | S.pair r i ∈ T} z

theorem fixed_step (r z : S.Num) (B T : Set S.Num) :
    fixedStep.holds S [z,r] [T,B] ↔ fixed S {i | S.pair r i ∈ T} z := by
  simp only [fixedStep,Form.holds_imp,Form.holds,holds_oracle]
  rfl

theorem paired_step (r z : S.Num) (B T : Set S.Num) :
    pairedStep.holds S [z,r] [T,B] ↔ paired S {i | S.pair r i ∈ T} z := by
  simp only [pairedStep,Form.holds_imp,Form.holds,holds_oracle,eval_plug,eval_num]
  rfl

theorem holds_columns {p : Form} {F : Rule S}
    (e : ∀ r z B T, p.holds S [z,r] [T,B] ↔ F {i | S.pair r i ∈ T} z)
    (B T : Set S.Num) :
    (towerWith p).holds S [] [T,B] ↔ Columns S F B T := by
  simp only [towerWith,Form.holds,Form.holds_all,Form.holds_iff,e]
  rfl

end Idempotent_Ultrafilters.Higher.Second.Oracle
