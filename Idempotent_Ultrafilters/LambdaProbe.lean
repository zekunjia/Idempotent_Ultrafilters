module

public import Idempotent_Ultrafilters.LambdaAddresses
public import Idempotent_Ultrafilters.LambdaMuxCases
public import Idempotent_Ultrafilters.LambdaTemplate

/-! # Numerical operands and oracle addresses of atomic instructions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block

open Internal.Truth (Expr Program)
open Internal.Jump.Prefix Encodable

variable {C : Frame}

private theorem operands (d : Block) (t u : Internal.Truth.Term) (k : ℕ)
    (h : ∀ n, (d.form n).code = [(k,Nat.pair t.code u.code)]) (i l z : C.Num) :
    C.unary s_pr (d.loc i l z) = C.value t z ∧ C.unary t_pr (d.loc i l z) = C.value u z := by
  have a := Frame.Computes.var C (Frame.args3 i l z)
  have p := d.computes (a 0) (a 1) (a 2)
  apply (((p.unary s_pr).eq ((a 2).unary t.primrec)).and
    ((p.unary t_pr).eq ((a 2).unary u.primrec))).valid
  intro x
  simp only [h,List.cons_append,s,Internal.Jump.Prefix.t,arg_addr,param_addr,
    Nat.unpair_pair,value_eq,and_self]

theorem eq_s (b : Block) (t u : Internal.Truth.Term) (i l z : C.Num) :
    C.unary s_pr ((b.fill (.eq t u)).loc i l z) = C.value t z :=
  (operands (b.fill (.eq t u)) t u 0 (fun _ => rfl) i l z).1

theorem eq_t (b : Block) (t u : Internal.Truth.Term) (i l z : C.Num) :
    C.unary t_pr ((b.fill (.eq t u)).loc i l z) = C.value u z :=
  (operands (b.fill (.eq t u)) t u 0 (fun _ => rfl) i l z).2

theorem lt_s (b : Block) (t u : Internal.Truth.Term) (i l z : C.Num) :
    C.unary s_pr ((b.fill (.lt t u)).loc i l z) = C.value t z :=
  (operands (b.fill (.lt t u)) t u 1 (fun _ => rfl) i l z).1

theorem lt_t (b : Block) (t u : Internal.Truth.Term) (i l z : C.Num) :
    C.unary t_pr ((b.fill (.lt t u)).loc i l z) = C.value u z :=
  (operands (b.fill (.lt t u)) t u 1 (fun _ => rfl) i l z).2

private theorem query (d : Block) (t : Internal.Truth.Term) (k : ℕ)
    (h : ∀ n, (d.form n).code = [(k,t.code)]) (i l z : C.Num) :
    C.unary probeAddr_pr (d.loc i l z) = C.pair (C.numeral (encode ([] : Program))) (C.value t z) ∧
      C.unary output_pr (d.loc i l z) = C.value t z := by
  have a := Frame.Computes.var C (Frame.args3 i l z)
  have p := d.computes (a 0) (a 1) (a 2)
  have v := (a 2).unary t.primrec
  have q := (Frame.Computes.num C (Frame.args3 i l z) (encode ([] : Program))).binary v
    Primrec₂.natPair
  apply (((p.unary probeAddr_pr).eq q).and ((p.unary output_pr).eq v)).valid
  intro x
  simp only [h,List.cons_append,probeAddr,output,arg_addr,param_addr,value_eq]
  exact ⟨rfl,trivial⟩

theorem probe_addr (b : Block) (t : Internal.Truth.Term) (i l z : C.Num) :
    C.unary probeAddr_pr ((b.fill (.probe t)).loc i l z) =
      C.pair (C.numeral (encode ([] : Program))) (C.value t z) :=
  (query (b.fill (.probe t)) t 2 (fun _ => rfl) i l z).1

theorem switch_addr (b : Block) (t : Internal.Truth.Term) (i l z : C.Num) :
    C.unary probeAddr_pr ((b.fill (.switched t)).loc i l z) =
      C.pair (C.numeral (encode ([] : Program))) (C.value t z) :=
  (query (b.fill (.switched t)) t 3 (fun _ => rfl) i l z).1

theorem switch_output (b : Block) (t : Internal.Truth.Term) (i l z : C.Num) :
    C.unary output_pr ((b.fill (.switched t)).loc i l z) = C.value t z :=
  (query (b.fill (.switched t)) t 3 (fun _ => rfl) i l z).2

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block
