module

public import Idempotent_Ultrafilters.FcFiniteTestsCore
public import Idempotent_Ultrafilters.LambdaWord
public import Idempotent_Ultrafilters.LambdaNumber
public import Idempotent_Ultrafilters.SatClip

/-! # Finite tests for elementary numerical frames -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace History

open Internal.SatLang

abbrev entry := read

def put (s p : ℕ) := write s p.unpair.1 p.unpair.2

theorem entry_pr : Primrec₂ entry := read_pr

theorem put_pr : Primrec₂ put :=
  (write_pr Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).to₂

end History

namespace Tables

open Frame.RelFormula

def x := Pure.var 0
def y := Pure.var 1
def z := Pure.var 2
def w := Pure.var 3
def O := Pure.zero
def s := Pure.succ
def one := s O
def pair := Pure.pair
def fst := Pure.prim (Primrec.fst.comp Primrec.unpair)
def snd := Pure.prim (Primrec.snd.comp Primrec.unpair)
def is0 (a : Pure) := eq a O
def nz (a : Pure) := neg (is0 a)
def sub := Pure.bin Primrec.nat_sub
def le (a b : Pure) := is0 (sub a b)
def lt (a b : Pure) := neg (le b a)
def maxx := Pure.bin Primrec.nat_max
def minn := Pure.bin Primrec.nat_min
def bar := Pure.prim (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
def sign := Pure.prim (Primrec.nat_min.comp Primrec.id (Primrec.const 1))
def pick (a b c : Pure) := Search.ppick c a b
def entry := Pure.bin History.entry_pr
def save (a b c : Pure) := Pure.bin History.put_pr a (pair b c)
def len := Pure.prim Word.length_pr
def bit := Pure.bin Word.bit_pr
def diff := Pure.bin Word.diff_pr
def pre (a b : Pure) := is0 (.bin Word.extendsB_pr a b)
def flip := Pure.bin Word.flip_pr
def ext := Pure.bin Word.extend_pr

def injectiveTest : FiniteTest := imp (eq (s x) (s y)) (eq x y)
def positiveTest : FiniteTest := imp (nz x) (eq (minn x one) one)
def unarySuccTest : FiniteTest := eq (.prim Primrec.succ x) (s x)
def maxZeroTest : FiniteTest := iff (is0 (maxx x y)) (and (is0 x) (is0 y))
def barZeroTest : FiniteTest := iff (is0 (bar x)) (nz x)
def eqZeroTest : FiniteTest := iff (and (le x y) (le y x)) (eq x y)
def minOneTest : FiniteTest := iff (is0 (sign x)) (is0 x)
def minYesTest : FiniteTest := imp (nz x) (eq (sign x) one)
def minBoundTest : FiniteTest := le (sign x) one
def barBoundTest : FiniteTest := le (bar x) one
def leftTest : FiniteTest := eq (fst (pair x y)) x
def rightTest : FiniteTest := eq (snd (pair x y)) y
def surjTest : FiniteTest := eq (pair (fst x) (snd x)) x
def orderTest : FiniteTest := or (le x y) (le y x)
def leastTest : FiniteTest := le O x
def ltSuccTest : FiniteTest := lt x (s x)
def succLeTest : FiniteTest := iff (le (s x) y) (lt x y)
def splitTest : FiniteTest := imp (le x (s y)) (or (le x y) (eq x (s y)))
def transTest : FiniteTest := imp (le x y) (imp (le y z) (le x z))
def predecessorTest : FiniteTest := eq (.prim Primrec.pred (s x)) x
def pickLeftTest : FiniteTest := imp (is0 z) (eq (pick x y z) x)
def pickRightTest : FiniteTest := imp (nz z) (eq (pick x y z) y)
def histEqTest : FiniteTest := eq (entry (save x y z) y) z
def histNeTest : FiniteTest := imp (neg (eq w y)) (eq (entry (save x y z) w) (entry x w))
def emptyLengthTest : FiniteTest := eq (len O) O
def bitBoundTest : FiniteTest := le (bit x y) one
def prefixLenTest : FiniteTest := imp (pre x y) (le (len x) (len y))
def prefixBitTest : FiniteTest := imp (pre x y) (imp (lt z (len x)) (eq (bit x z) (bit y z)))
def prefixWitnessTest : FiniteTest := imp (le (len x) (len y)) (imp (neg (pre x y)) (and (lt (diff x y) (len x)) (neg (eq (bit x (diff x y)) (bit y (diff x y))))))
def flipTwiceTest : FiniteTest := eq (flip x (flip x y)) y
def flipLenTest : FiniteTest := eq (len (flip x y)) (len y)
def flipBeforeTest : FiniteTest := imp (lt z (len y)) (imp (lt z x) (eq (bit (flip x y) z) (bit y z)))
def flipAfterTest : FiniteTest := imp (lt z (len y)) (imp (neg (lt z x)) (eq (bit (flip x y) z) (bar (bit y z))))
def extendTest : FiniteTest := and (pre x (ext x y)) (lt y (len (ext x y)))

structure Base (C : Carrier) : Prop where
  injective : FiniteTest.Valid C injectiveTest
  positive : FiniteTest.Valid C positiveTest
  unarySucc : FiniteTest.Valid C unarySuccTest
  maxZero : FiniteTest.Valid C maxZeroTest
  barZero : FiniteTest.Valid C barZeroTest
  eqZero : FiniteTest.Valid C eqZeroTest
  minOne : FiniteTest.Valid C minOneTest
  minYes : FiniteTest.Valid C minYesTest
  minBound : FiniteTest.Valid C minBoundTest
  barBound : FiniteTest.Valid C barBoundTest
  left : FiniteTest.Valid C leftTest
  right : FiniteTest.Valid C rightTest
  surj : FiniteTest.Valid C surjTest
  order : FiniteTest.Valid C orderTest
  least : FiniteTest.Valid C leastTest
  ltSucc : FiniteTest.Valid C ltSuccTest
  succLe : FiniteTest.Valid C succLeTest
  split : FiniteTest.Valid C splitTest
  trans : FiniteTest.Valid C transTest
  predecessor : FiniteTest.Valid C predecessorTest
  pickLeft : FiniteTest.Valid C pickLeftTest
  pickRight : FiniteTest.Valid C pickRightTest
  histEq : FiniteTest.Valid C histEqTest
  histNe : FiniteTest.Valid C histNeTest
  emptyLength : FiniteTest.Valid C emptyLengthTest
  bitBound : FiniteTest.Valid C bitBoundTest
  prefixLen : FiniteTest.Valid C prefixLenTest
  prefixBit : FiniteTest.Valid C prefixBitTest
  prefixWitness : FiniteTest.Valid C prefixWitnessTest
  flipTwice : FiniteTest.Valid C flipTwiceTest
  flipLen : FiniteTest.Valid C flipLenTest
  flipBefore : FiniteTest.Valid C flipBeforeTest
  flipAfter : FiniteTest.Valid C flipAfterTest
  extend : FiniteTest.Valid C extendTest

end Tables

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
