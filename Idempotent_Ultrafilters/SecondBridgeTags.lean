module

public import Idempotent_Ultrafilters.SecondOracleStandard
public import Idempotent_Ultrafilters.ProgramIndexStd

/-! # Numerical addresses for the separate-list interpreter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Lambda.Henkin Internal.Jump PRCode Nat.Partrec Denumerable Encodable

def splitFn (n : ℕ) := encode (Lists.split (ofNat Trace n))
def joinFn (n : ℕ) := encode (Lists.join (ofNat Lists.Block n))

theorem splitPr : Primrec splitFn :=
  Primrec.encode.comp (Lists.split_pr.comp (Primrec.ofNat Trace))

theorem joinPr : Primrec joinFn :=
  Primrec.encode.comp (Lists.join_pr.comp (Primrec.ofNat Lists.Block))

noncomputable def splitCode := encode (program splitPr)
noncomputable def joinCode := encode (program joinPr)

def copy : Code := .pair .left .right
def againCopy : Code := .comp copy copy

/-- The wrappers use different syntactic identities. A specialization
has right operand `right`, and therefore can never be either wrapper. -/
def firstTag := encode copy
def secondTag := encode againCopy

theorem tags : firstTag ≠ secondTag ∧ firstTag ≠ 3 ∧ secondTag ≠ 3 := by
  change encode copy ≠ encode againCopy ∧ encode copy ≠ encode Code.right ∧
    encode againCopy ≠ encode Code.right
  simp [copy,againCopy]

noncomputable section

def asList (c : ℕ) := Lists.convert splitPr c

def fromDiag : PRCode 1 :=
  let e := indexNat.at2 (.get 0 : PRCode 1) (.get 0)
  let s := (codeNode 6).at2 (num splitCode) e
  (codeNode 6).at2 s (num firstTag)

def pairProgram : ℕ := encode (Code.comp (ofNat Code (asList Frame.pairedMachine.code)) againCopy)

def pairRoot {n : ℕ} : PRCode n :=
  (codeNode 6).at2 (num (asList Frame.pairedMachine.code)) (num secondTag)

def unDiag : PRCode 1 :=
  let s := left.at1 (codeBody 6)
  let e := right.at1 ((codeBody 6).at1 s)
  left.at1 (indexData.at1 e)

/-- Dispatch at a pair (program,input). The first case is a compiler
for a diagonal search; the second and third are specializations of the
two generators; the fourth is the paired generator. Every guard checks
the complete address. The fallback joins the two query lists. -/
def toDiag : PRCode 2 :=
  let e := (.get 0 : PRCode 2)
  let x := (.get 1 : PRCode 2)
  let a := right.at1 (indexData.at1 e)
  let u := unDiag.at1 e
  let c := fun k => indexNat.at2 (num k) a
  ifEq e (fromDiag.at1 u) u <|
    ifEq e (c (asList Frame.projector.code)) (c Frame.projector.code) <|
    ifEq e (c (asList Frame.stageMachine.code)) (c Frame.stageMachine.code) <|
    ifEq e pairRoot (indexNat.at2 (num Frame.pairedMachine.code) x)
      (indexNat.at2 ((codeNode 6).at2 (num joinCode) e) x)

end

end Idempotent_Ultrafilters.Higher.Second.Bridge
