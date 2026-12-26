module

public import Idempotent_Ultrafilters.LambdaJoined
public import Idempotent_Ultrafilters.LambdaUniformRank

/-!
# Reading an unmodified expression code in a joined truth table

The rank and program are standard numerals. The numerical assignment
and all bound variables may be nonstandard. In particular, a direct
previous-predicate read uses instruction four, not a substituted program.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Internal.Truth (Expr Program)
open Internal.Jump.Prefix Encodable Denumerable

namespace Frame

variable {C : Frame} {B : C.Num → Prop} {t : C.Real}


theorem Ranked.agreement (h : C.Ranked B t) (p : Expr) (z : C.Num) :
    C.column t (C.numeral p.code.length) (C.pair (C.numeral (encode p.code)) z) ↔
      C.run B B p z := by
  let b := Block.fixed p
  have l : b.len C.zero = C.numeral p.code.length := C.unary_numeral b.size_pr 0
  have loc : b.add C.zero (C.numeral (encode ([] : Program))) = C.numeral (encode p.code) := by
    refine (C.binary_numeral b.put_pr 0 (encode ([] : Program))).trans ?_
    simp [Block.put, b, Block.fixed]
  have d := Block.fixed_stable h p C.zero (b.len C.zero) (.refl _)
    (C.numeral (encode ([] : Program))) z
  change C.column t (b.len C.zero) (C.pair (b.add C.zero _) z) ↔ _ at d
  rwa [l, loc] at d

end Frame

open Frame

namespace Chain

variable {C : Chain}

theorem truth_agreement {Γ : Ctx} {a : Assignment C.tower Γ}
    (ht : C.frame.Truth) (b x : Term Γ R) (e : Term Γ N) (p : Expr) (z : C.Num)
    (he : C.val a e = C.frame.pair (C.frame.numeral p.code.length) (C.frame.pair (C.frame.numeral (encode p.code)) z)) :
    C.Holds a (holdsAt b x e) ↔
      C.frame.run (C.frame.joined (C.val a b) (C.val a x)) (C.frame.joined (C.val a b) (C.val a x)) p z := by
  rw [holds_at, he, left_pair, right_pair]
  constructor
  · rintro ⟨t, h, d⟩
    exact (h.agreement p z).mp d
  · intro d
    obtain ⟨t, h⟩ := ht.table (B := C.frame.joined (C.val a b) (C.val a x))
      (C.frame.joined_numeric _ _)
    exact ⟨t, h, (h.agreement p z).mpr d⟩

end Chain

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
