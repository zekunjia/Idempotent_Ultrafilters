module

public import Idempotent_Ultrafilters.LambdaDefFn
public import Idempotent_Ultrafilters.LambdaBetaNat

/-! # An arithmetic graph for the remainder decoder -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.DefFn

/-- The quotient is a bound variable; only addition, multiplication,
order and pairing projections occur in the defining template. -/
theorem beta (C : Frame) :
    C.DefFn (fun z => C.binary Beta.get_pr (C.left z) (C.right z)) := by
  let z : Internal.Truth.Term := .left (.left .arg)
  let w : Internal.Truth.Term := .right (.left .arg)
  let d : Internal.Truth.Term := .add (.mul (.add (.right z) (.num 1))
    (.right (.left z))) (.num 1)
  refine ⟨.ex (.conj (.eq (.add w (.mul d (.right .arg))) (.left (.left z)))
    (.lt w d)), fun _ _ a b => ?_⟩
  simp only [run, z, w, d, value_left, value_right, value_arg, value_num,
    value_add, value_mul, left_pair, right_pair]
  constructor
  · rintro ⟨q, eqn, lt⟩
    have i := Computes.var C (args3 a b q)
    have one := Computes.num C (args3 a b q) 1
    have n := (i 0).unary (Primrec.fst.comp Primrec.unpair)
    have k := (i 0).unary (Primrec.snd.comp Primrec.unpair)
    have x := n.unary (Primrec.fst.comp Primrec.unpair)
    have y := n.unary (Primrec.snd.comp Primrec.unpair)
    have m := ((k.binary one Primrec.nat_add).binary y Primrec.nat_mul).binary one Primrec.nat_add
    have e := ((i 1).binary (m.binary (i 2) Primrec.nat_mul) Primrec.nat_add).eq x
    refine (e.and ((i 1).lt m) |>.imp ((n.binary k Beta.get_pr).eq (i 1))).valid ?_ ⟨eqn,lt⟩
    intro t h
    unfold Beta.get Nat.beta
    rw [← h.1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.2]
  · rintro rfl
    have i := Computes.var C (fun _ => a) 0
    have one := Computes.num C (fun _ => a) 1
    have n := i.unary (Primrec.fst.comp Primrec.unpair)
    have k := i.unary (Primrec.snd.comp Primrec.unpair)
    have x := n.unary (Primrec.fst.comp Primrec.unpair)
    have y := n.unary (Primrec.snd.comp Primrec.unpair)
    have m := ((k.binary one Primrec.nat_add).binary y Primrec.nat_mul).binary one Primrec.nat_add
    have q := x.binary m Primrec.nat_div
    have r := n.binary k Beta.get_pr
    have e := (r.binary (m.binary q Primrec.nat_mul) Primrec.nat_add).eq x
    refine ⟨_, (e.and (r.lt m)).valid ?_⟩
    exact fun _ => ⟨Nat.mod_add_div _ _, Nat.mod_lt _ (Nat.succ_pos _)⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.DefFn
