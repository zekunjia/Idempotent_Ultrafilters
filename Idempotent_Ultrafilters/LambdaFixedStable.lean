module

public import Idempotent_Ultrafilters.LambdaStable

/-! # Stability at a fixed unmodified seed expression -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block

open Internal.Truth (Program Expr)
open Internal.Jump.Prefix Encodable Denumerable

variable {C : Frame}

variable {B : C.Num → Prop} {t : C.Real}


/-- The raw program does not insert an argument-change instruction at a
previous-predicate read. Its two predicate inputs denote the same oracle. -/
theorem fixed_stable (h : C.Ranked B t) (p : Expr) (i : C.Num) :
    StableAt (fixed p) t i (C.run B B p) := by
  have base := probe_stable h (fixed (.probe .arg)) i
  induction p with
  | eq v w => exact base.fill h (.eq v w)
  | lt v w => exact base.fill h (.lt v w)
  | probe v => exact base.fill h (.probe v)
  | switched v => exact base.fill h (.switched v)
  | atArg v p ih => exact ih.fill h (.prev v)
  | prev v =>
    intro s hs l z
    obtain ⟨r, rfl, _⟩ := reduce _ _ _ hs
    have a := Frame.Computes.var C (Frame.args3 i l z)
    have e : C.unary probeAddr_pr ((fixed (.prev v)).loc i l z) =
        C.pair (C.numeral (encode ([] : Program))) (C.value v z) := by
      apply ((((fixed (.prev v)).computes (a 0) (a 1) (a 2)).unary probeAddr_pr).eq
        ((Frame.Computes.num C _ (encode ([] : Program))).binary
          ((a 2).unary v.primrec) Primrec₂.natPair)).valid
      intro x
      simp only [fixed, Expr.code, List.cons_append, probeAddr, output, arg_addr,
        param_addr, value_eq]
      rfl
    rw [h.2, C.jump_step, C.branch4 _ _ ((fixed (.prev v)).tag_eq (k := 4)
      (fun _ => ⟨_, _, rfl⟩) i l z), e, h.empty, Frame.run]
  | neg p ih =>
    intro s hs l z
    obtain ⟨r, rfl, sm⟩ := reduce _ _ _ hs
    have a := Frame.Computes.var C (Frame.args3 i l z)
    have e : C.unary subAddr_pr ((fixed p.neg).loc i l z) = (fixed p).loc i l z := by
      apply ((((fixed p.neg).computes (a 0) (a 1) (a 2)).unary subAddr_pr).eq
        ((fixed p).computes (a 0) (a 1) (a 2))).valid
      intro x
      simp only [fixed, Expr.code, List.cons_append, subAddr, arg_addr, body_addr]
    rw [h.2, C.jump_step, C.branch5 _ _ ((fixed p.neg).tag_eq (k := 5)
      (fun _ => ⟨_, _, rfl⟩) i l z), e,
      ih r (sm (fixed p) (fun _ => by simp [size, fixed, Expr.code])), Frame.run]
  | conj p q ih jh =>
    intro s hs l z
    obtain ⟨r, rfl, sm⟩ := reduce _ _ _ hs
    have a := Frame.Computes.var C (Frame.args3 i l z)
    have b := (fixed (p.conj q)).computes (a 0) (a 1) (a 2)
    have e : C.unary subAddr_pr ((fixed (p.conj q)).loc i l z) =
        (fixed p).loc i ((fixed q).add i l) z ∧
        C.unary nextAddr_pr ((fixed (p.conj q)).loc i l z) = (fixed q).loc i l z := by
      have tail := (a 0).binary (a 1) (fixed q).put_pr
      apply (((b.unary subAddr_pr).eq ((fixed p).computes (a 0) tail (a 2))).and
        ((b.unary nextAddr_pr).eq ((fixed q).computes (a 0) (a 1) (a 2)))).valid
      intro x
      simp [fixed, Expr.code, subAddr, nextAddr, second, arg_addr, body_addr, put, span_eq]
    rw [h.2, C.jump_step, C.branch6 _ _ ((fixed (p.conj q)).tag_eq (k := 6)
      (fun _ => ⟨_, _, rfl⟩) i l z), e.1, e.2,
      ih r (sm (fixed p) (fun _ => by simp [size, fixed, Expr.code])),
      jh r (sm (fixed q) (fun _ => by simp [size, fixed, Expr.code])), Frame.run]
  | ex p ih =>
    intro s hs l z
    obtain ⟨r, rfl, sm⟩ := reduce _ _ _ hs
    rw [h.2, C.jump_step, C.branch7 _ _ ((fixed p.ex).tag_eq (k := 7)
      (fun _ => ⟨_, _, rfl⟩) i l z), Frame.run]
    apply exists_congr
    intro m
    have a := Frame.Computes.var C (fun j => if j = 3 then m else Frame.args3 i l z j)
    have e : C.binary quantAddr_pr ((fixed p.ex).loc i l z) m =
        (fixed p).loc i l (C.pair z m) := by
      apply ((((fixed p.ex).computes (a 0) (a 1) (a 2)).binary (a 3) quantAddr_pr).eq
        ((fixed p).computes (a 0) (a 1) ((a 2).binary (a 3) Primrec₂.natPair))).valid
      intro x
      simp only [quantAddr, fixed, Expr.code, List.cons_append, body_addr, arg_addr]
    rw [e, ih r (sm (fixed p) (fun _ => by simp [size, fixed, Expr.code]))]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block
