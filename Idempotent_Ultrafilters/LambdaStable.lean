module

public import Idempotent_Ultrafilters.LambdaReduce
public import Idempotent_Ultrafilters.LambdaProbe
public import Idempotent_Ultrafilters.LambdaEmpty
public import Idempotent_Ultrafilters.LambdaAddresses

/-! # The suffix and excess rank do not affect a completed evaluation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block

open Internal.Truth (Program Expr)
open Internal.Jump.Prefix Encodable Denumerable

variable {C : Frame}

variable {b : Block} {B Y : C.Num → Prop} {t : C.Real} {i : C.Num}

theorem probe_stable (h : C.Ranked B t) (b : Block) (i : C.Num) :
    StableAt (b.fill (.probe .arg)) t i B := by
  intro s hs l z
  obtain ⟨r,rfl,_⟩ := reduce _ _ _ hs
  rw [h.2,C.jump_step,C.branch2 _ _ ((b.fill (.probe .arg)).tag_eq
    (k := 2) (fun _ => ⟨_,_,rfl⟩) i l z),
    probe_addr,
    h.empty,C.value_arg]

theorem StableAt.fill (Y0 : StableAt b t i Y) (h : C.Ranked B t) (p : Expr) :
    StableAt (b.fill p) t i (C.run B Y p) := by
  induction p with
  | eq v w =>
    intro s hs l z
    obtain ⟨r,rfl,_⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch0 _ _ ((b.fill (.eq v w)).tag_eq
      (k := 0) (fun _ => ⟨_,_,rfl⟩) i l z),
      eq_s,
      eq_t,Frame.run]
  | lt v w =>
    intro s hs l z
    obtain ⟨r,rfl,_⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch1 _ _ ((b.fill (.lt v w)).tag_eq
      (k := 1) (fun _ => ⟨_,_,rfl⟩) i l z),
      lt_s,
      lt_t,Frame.run]
  | probe v =>
    intro s hs l z
    obtain ⟨r,rfl,_⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch2 _ _ ((b.fill (.probe v)).tag_eq
      (k := 2) (fun _ => ⟨_,_,rfl⟩) i l z),
      probe_addr,
      h.empty,Frame.run]
  | switched v =>
    intro s hs l z
    obtain ⟨r,rfl,_⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch3 _ _ ((b.fill (.switched v)).tag_eq
      (k := 3) (fun _ => ⟨_,_,rfl⟩) i l z),
      switch_addr,
      switch_output,
      h.empty,Frame.run]
  | prev v =>
    intro s hs l z
    obtain ⟨r,rfl,sm⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch8 _ _ ((b.fill (.prev v)).tag_eq
      (k := 8) (fun _ => ⟨_,_,rfl⟩) i l z),
      at_prev,
      Y0 r (sm b (fun _ => by simp [size,Block.fill,Expr.subst,Expr.code])),Frame.run]
    rfl
  | neg p ih =>
    intro s hs l z
    obtain ⟨r,rfl,sm⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch5 _ _ ((b.fill (.neg p)).tag_eq
      (k := 5) (fun _ => ⟨_,_,rfl⟩) i l z),
      sub_neg,
      ih r (sm (b.fill p) (fun _ => by simp [size,Block.fill,Expr.subst,Expr.code])),Frame.run]
  | conj p q ih jh =>
    intro s hs l z
    obtain ⟨r,rfl,sm⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch6 _ _ ((b.fill (.conj p q)).tag_eq
      (k := 6) (fun _ => ⟨_,_,rfl⟩) i l z),
      sub_conj,
      next_conj,
      ih r (sm (b.fill p) (fun _ => by simp [size,Block.fill,Expr.subst,Expr.code])),
      jh r (sm (b.fill q) (fun _ => by simp [size,Block.fill,Expr.subst,Expr.code])),Frame.run]
  | ex p ih =>
    intro s hs l z
    obtain ⟨r,rfl,sm⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch7 _ _ ((b.fill (.ex p)).tag_eq
      (k := 7) (fun _ => ⟨_,_,rfl⟩) i l z),Frame.run]
    apply exists_congr
    intro m
    rw [quant_ex,ih r (sm (b.fill p) (fun _ => by simp [size,Block.fill,Expr.subst,Expr.code]))]
  | atArg v p ih =>
    intro s hs l z
    obtain ⟨r,rfl,sm⟩ := reduce _ _ _ hs
    rw [h.2,C.jump_step,C.branch8 _ _ ((b.fill (.atArg v p)).tag_eq
      (k := 8) (fun _ => ⟨_,_,rfl⟩) i l z),
      at_arg,
      ih r (sm (b.fill p) (fun _ => by simp [size,Block.fill,Expr.subst,Expr.code])),Frame.run]
    rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Block
