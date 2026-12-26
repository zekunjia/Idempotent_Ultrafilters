module

public import Idempotent_Ultrafilters.SecondGraphs
public import Idempotent_Ultrafilters.LambdaRegions

/-! # Coding sets by bit graphs and reading back zero sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace System

variable {S : System} (h : S.Base) (l : Tables.Base S.carrier)

def Base.model : Frame false where
  toCarrier := S.carrier
  localRules _ := l
  fullRules := by simp
  succ_ne_zero := h.nonzero
  positive x := l.positive x S.zero S.zero S.zero
  identity := ⟨⟨id,h.qf (.eq Expr.first.left Expr.first.right)⟩,fun _ => rfl⟩
  constant x := ⟨⟨fun _ => x,h.qf (.eq (.param x) Expr.first.right)⟩,fun _ => rfl⟩
  compose f g := ⟨⟨_,compose l h f g⟩,fun _ => rfl⟩
  pointwise p f := ⟨⟨_,pointwise l h p f⟩,fun _ => rfl⟩
  zip p f g := ⟨⟨_,zip l h p f g⟩,fun _ => rfl⟩
  real_induction f := h.induce (P := fun i => f.val i = S.zero) (read l f Expr.first (.param S.zero))

open scoped Classical

noncomputable def bit (X : Set S.Num) (i : S.Num) : S.Num :=
  if i ∈ X then S.zero else S.succ S.zero

include h

theorem graph_bit {X : Set S.Num} (a : X ∈ S.sets) : S.graph (bit X) ∈ S.sets := by
  have d := Matrix.mem Expr.first.left a
  have m := h.qf (P := fun z => (S.left z ∈ X ∧ S.zero = S.right z) ∨
    (S.left z ∉ X ∧ S.succ S.zero = S.right z)) ((d.both (.eq (.param S.zero) Expr.first.right)).either
    (d.neg.both (.eq (.param (S.succ S.zero)) Expr.first.right)))
  refine Eq.mp (congrArg (· ∈ S.sets) ?_) m
  ext z
  simp only [graph,Set.mem_ofPred_eq,bit]
  split <;> simp_all

theorem bit_zero {X : Set S.Num} (i : S.Num) : bit X i = S.zero ↔ i ∈ X := by
  by_cases a : i ∈ X <;> simp [bit,a,h.nonzero]

theorem bit_bound {X : Set S.Num} (a : X ∈ S.sets) :
    (h.model l).Bits ⟨bit X,graph_bit h a⟩ := by
  intro i
  change (h.model l).LE (bit X i) (S.succ S.zero)
  unfold bit
  split
  · exact (h.model l).zero_le _
  · exact or_self_iff.mp ((h.model l).le_total _ _)

include l in
theorem zeros (f : S.FunctionGraph) : {i | f.val i = S.zero} ∈ S.sets :=
  h.qf (read l f Expr.first (.param S.zero))

end System

end Idempotent_Ultrafilters.Higher.Second
