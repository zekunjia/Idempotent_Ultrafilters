module

public import Idempotent_Ultrafilters.WeakBetaTrace

/-! # Expressing the remainder relation using elementary arithmetic -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

variable {f g p : C.Num → C.Num}

theorem def_zero : C.DefFn (fun _ => d.M.zero) := by
  rw [← d.implements.zero]
  exact .zero C

theorem def_one : C.DefFn (fun _ => d.M.one) := by
  rw [PRCode.Model.one,← d.implements.zero,← d.implements.succ]
  exact .num C 1

theorem def_add (a : C.DefFn f) (b : C.DefFn g) :
    C.DefFn fun z => d.M.plus (f z) (g z) := by
  rw [← d.implements.as_add d.core]
  simpa only [value_add,value_left,value_right,value_arg,left_pair,right_pair] using
    (DefFn.term C (.add (.left .arg) (.right .arg))).comp (a.pair b)

theorem def_mul (a : C.DefFn f) (b : C.DefFn g) :
    C.DefFn fun z => d.M.times (f z) (g z) := by
  rw [← d.implements.as_mul d.core]
  simpa only [value_mul,value_left,value_right,value_arg,left_pair,right_pair] using
    (DefFn.term C (.mul (.left .arg) (.right .arg))).comp (a.pair b)

theorem def_succ (a : C.DefFn f) : C.DefFn fun i => d.M.succ (f i) := by
  have e := d.def_add a d.def_one
  simp only [PRCode.Model.one,d.M.plus_succ,d.M.plus_zero] at e
  exact e

theorem def_lt (a : C.DefFn f) (b : C.DefFn g) :
    C.DefPred fun z => d.M.Lt (f z) (g z) := by
  unfold PRCode.Model.Lt PRCode.Model.Le
  rw [← d.implements.as_sub d.core,← d.implements.zero]
  exact a.lt b

theorem def_modulus (a : C.DefFn f) (b : C.DefFn g) :
    C.DefFn fun z => d.modulus (f z) (g z) :=
  d.def_add (d.def_mul (d.def_succ b) a) d.def_one

theorem def_cong (h : C.DefFn p) (a : C.DefFn f) (b : C.DefFn g) :
    C.DefPred fun z => d.Cong (p z) (f z) (g z) := by
  change C.DefPred fun z => ∃ u v, d.M.plus (f z) (d.M.times (p z) u) =
    d.M.plus (g z) (d.M.times (p z) v)
  apply DefPred.ex
  apply DefPred.ex
  have l := DefFn.left C
  have r := DefFn.right C
  have m := h.comp (l.comp l)
  exact (d.def_add (a.comp (l.comp l)) (d.def_mul m (r.comp l))).eq
    (d.def_add (b.comp (l.comp l)) (d.def_mul m r))

theorem def_entry (s : C.DefFn p) (i : C.DefFn f) (w : C.DefFn g) :
    C.DefPred fun z => d.Entry (p z) (f z) (g z) :=
  have m := d.def_modulus ((DefFn.right C).comp s) i
  (d.def_lt w m).and (d.def_cong m ((DefFn.left C).comp s) w)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
