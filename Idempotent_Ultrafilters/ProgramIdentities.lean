module

public import Idempotent_Ultrafilters.ProgramVocabulary

/-! # Explicit interpretations for the arithmetic symbols -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode


open Lambda Lambda.Henkin

namespace Vocabulary.Implements

variable {V : Vocabulary} {C : Carrier} {M : Model C.Num} (h : V.Implements C M) (k : V.Core)

include h k

theorem as_succ : C.unary Primrec.succ = M.succ :=
  (h.use1 Primrec.succ (x := PRCode.succ) (k.one (by simp [core1]))
    (funext std_succ)).trans (funext fun a => M.run_succ (v1 a))

theorem as_pred : C.unary Primrec.pred = M.previous :=
  h.use1 _ (x := PRCode.pred) (k.one (by simp [core1]))
    (funext std_previous)

theorem as_bar : C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) = M.bar :=
  h.use1 _ (x := PRCode.bar) (k.one (by simp [core1]))
    (funext std_bar)

theorem as_sign : C.unary (Primrec.nat_min.comp Primrec.id (Primrec.const 1)) = M.sign :=
  h.use1 _ (x := PRCode.sign) (k.one (by simp [core1]))
    (funext std_sign)

theorem as_left : C.unary (Primrec.fst.comp Primrec.unpair) = M.left :=
  h.use1 _ (x := PRCode.left) (k.one (by simp [core1]))
    (funext std_left)

theorem as_right : C.unary (Primrec.snd.comp Primrec.unpair) = M.right :=
  h.use1 _ (x := PRCode.right) (k.one (by simp [core1]))
    (funext std_right)

theorem as_add : C.binary Primrec.nat_add = M.plus :=
  h.use2 _ (x := PRCode.add) (k.two (by simp [core2]))
    (funext fun a => funext (std_plus a))

theorem as_mul : C.binary Primrec.nat_mul = M.times :=
  h.use2 _ (x := PRCode.mul) (k.two (by simp [core2]))
    (funext fun a => funext (std_times a))

theorem as_sub : C.binary Primrec.nat_sub = M.minus :=
  h.use2 _ (x := PRCode.sub) (k.two (by simp [core2]))
    (funext fun a => funext (std_minus a))

theorem as_min : C.binary Primrec.nat_min = M.minimum :=
  h.use2 _ (x := PRCode.min) (k.two (by simp [core2]))
    (funext fun a => funext (std_min a))

theorem as_max : C.binary Primrec.nat_max = M.maximum :=
  h.use2 _ (x := PRCode.max) (k.two (by simp [core2]))
    (funext fun a => funext (std_max a))

theorem as_pair : C.binary Primrec₂.natPair = M.pair :=
  h.use2 _ (x := PRCode.pair) (k.two (by simp [core2]))
    (funext fun a => funext (std_pair a))

theorem as_pick : C.binary Search.pickPrim = M.pick :=
  h.use2 _ (x := PRCode.pick) (k.two (by simp [core2]))
    (funext fun a => funext (std_pick a))

end Vocabulary.Implements

end Idempotent_Ultrafilters.Higher.PRCode
