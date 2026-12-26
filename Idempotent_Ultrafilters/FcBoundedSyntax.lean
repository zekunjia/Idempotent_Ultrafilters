module

public import Idempotent_Ultrafilters.FcSatSyntax
public import Idempotent_Ultrafilters.LambdaEnrichedDepth

/-!
# A bounded tree formula in the typed combinator language

A code labels every address, with zero denoting the root. Below the
specified depth, zero selects countable union and every other label
selects countable intersection. At the specified depth a label codes an
arbitrary finite list of binary words. No constraints are imposed on
the truth bits for addresses of greater depth.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

open Lambda.Henkin (Frame)
open Lambda.Henkin.FixedTree (size_pr entry_pr child_pr)
open Lambda.Henkin.Word (length_pr bit_pr)
open Lambda.Henkin.Frame.VarTree
open SatSyntax (less)

namespace VarTree

variable {Γ : Ctx}

def wordAt (x : Term Γ R) (s : Term Γ N) : Form Γ :=
  .all N (.imp (less (.var .here) ((un _ length_pr).atNum s.wk))
    (.eq (x.wk.atNum (.var .here)) (test₂ _ bit_pr s.wk (.var .here))))

def leafAt (x : Term Γ R) (l : Term Γ N) : Form Γ :=
  .ex N (.and (less (.var .here) ((un _ size_pr).atNum l.wk))
    (wordAt x.wk (test₂ _ entry_pr l.wk (.var .here))))

def node (c v : Term Γ R) (z : Term Γ N) : Form Γ :=
  let b := isZero (c.atNum z)
  let p := isZero (v.wk.atNum (test₂ _ child_pr z.wk (.var .here)))
  (b.and (.ex N p)).or (b.neg.and (.all N p))

def atHeight (h : Term Γ N) (c x v : Term Γ R) : Form Γ :=
  let z : Term (N::Γ) N := .var .here
  let d := (un _ depth_pr).atNum z
  let a := isZero (v.wk.atNum z)
  .and (bit v) (.and
    (.all N (.imp (.eq d h.wk) (a.iff (leafAt x.wk (c.wk.atNum z)))))
    (.all N (.imp (less d h.wk) (a.iff (node c.wk v.wk z)))))

def bounded (h : Term Γ N) (c x : Term Γ R) : Form Γ :=
  .ex R (.and (atHeight h.wk c.wk x.wk (.var .here))
    (isZero (Term.atNum (.var .here) (.num 0))))

open Chain

section

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (d : C.Framed indexed)

private theorem val_test₂ {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (x y : Term Γ N) :
    C.val e (test₂ f hf x y) = d.model.binary hf (C.val e x) (C.val e y) := rfl

theorem holds_wordAt_in (x : Term Γ R) (s : Term Γ N) :
    C.Holds e (wordAt x s) ↔ d.model.Along (C.val e s) (C.val e x) := by
  rw [wordAt,holds_all]
  erw [Frame.Along,d.numbers.forall]
  apply forall_congr'
  intro i
  rw [holds_imp,d.holds_less,holds_eq,d.val_atNum,d.val_atNum,val_test₂ d,val_wk,val_wk]
  rfl

theorem holds_leafAt_in (c x : Term Γ R) (z : Term Γ N) :
    C.Holds e (leafAt x (c.atNum z)) ↔
      leaves (C := d.model) (C.val e c) (C.val e z) (C.val e x) := by
  rw [leafAt,holds_ex]
  erw [leaves,d.numbers.exists]
  apply exists_congr
  intro j
  rw [holds_and,d.holds_less,holds_wordAt_in d,d.val_atNum,val_test₂ d,val_wk,val_wk]
  rfl

theorem holds_node_in (c v : Term Γ R) (z : Term Γ N) :
    C.Holds e (node c v z) ↔
      (op (C := d.model) (C.val e c)).eval
        (fun w => d.model.read (C.val e v) w = C.zero) (C.val e z) := by
  have step (i : Thread C.tower N) :
      C.Holds (Assignment.cons i e) (isZero (v.wk.atNum (test₂ _ child_pr z.wk (.var .here)))) ↔
        d.model.read (C.val e v) (d.model.binary child_pr (C.val e z) (embed C i)) = C.zero := by
    rw [holds_isZero,d.val_atNum,val_test₂ d,val_wk,val_wk]
    rfl
  rw [node,holds_or,holds_and,holds_and,holds_neg,holds_isZero,d.val_atNum,holds_all,holds_ex]
  erw [eval_op,d.numbers.exists,d.numbers.forall]
  exact or_congr (and_congr Iff.rfl (exists_congr step))
    (and_congr Iff.rfl (forall_congr' step))

end

variable {C : Chain} {e : Assignment C.tower Γ}

theorem holds_wordAt (x : Term Γ R) (s : Term Γ N) :
    C.Holds e (wordAt x s) ↔ C.frame.Along (C.val e s) (C.val e x) :=
  holds_wordAt_in C.indexedFrame x s

theorem holds_leafAt (c x : Term Γ R) (z : Term Γ N) :
    C.Holds e (leafAt x (c.atNum z)) ↔
      leaves (C := C.frame) (C.val e c) (C.val e z) (C.val e x) :=
  holds_leafAt_in C.indexedFrame c x z

theorem holds_node (c v : Term Γ R) (z : Term Γ N) :
    C.Holds e (node c v z) ↔
      (op (C := C.frame) (C.val e c)).eval
        (fun w => C.frame.read (C.val e v) w = C.zero) (C.val e z) :=
  holds_node_in C.indexedFrame c v z

end VarTree

def boundedTreeUniform : Form [] :=
  let u : Term [N,R,F] F := .var (.there (.there .here))
  .all F (.all R (.all N (.imp (free u) (disagreement u
    (VarTree.bounded (.var (.there .here)) (.var (.there (.there .here))) (.var .here))))))

end Idempotent_Ultrafilters.Higher.Fc.Henkin
