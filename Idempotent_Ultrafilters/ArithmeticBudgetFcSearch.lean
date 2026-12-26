module

public import Idempotent_Ultrafilters.ArithmeticBudgetFcSum
public import Idempotent_Ultrafilters.ArithmeticMinimalFcSearch
public import Idempotent_Ultrafilters.SearchExtraFc

/-!
# Degree-two search from the strict unboundedness clause

The numerical-observation certificate has one open choice premise.
Its closed instance requires just the fixed program stock, independently
of the rest of the vocabulary.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Minimal

open Term Search SmallSearch

variable {Γ : Ctx} {H : List (Form Γ)}

private theorem witness_later (x : Term Γ R) (i w : Term Γ N)
    (d : Trace H (isZero (x.atNum (plus i.succ w)))) : Trace H (later x i) := by
  apply Trace.witness w
  change Trace H (isZero ((x.wk.subst (plug w)).atNum (plus (i.wk.subst (plug w)).succ w)))
  rwa [drop_wk,drop_wk]

theorem Available.offset_tail (s : Available H) (x : Term Γ R) (i : Term Γ N)
    (d : Trace H (above x i)) : Trace H (later x i) := by
  apply Trace.obtain d
  let a : Term (N::Γ) N := .var .here
  let y : Term (N::Γ) N := i.wk
  let q := Form.and (isZero (diff a y)).neg (isZero (x.wk.atNum a))
  have k : Available (q::up H N) := (s.wk N).add
  have e : Trace (q::up H N) (isZero (minus a y)).neg :=
    .intro (.mp top.left.add ((k.diff_eq a y).add.trans top))
  have h := (k.subtract_offset a y e).input x.wk
  have t := witness_later x.wk y (lower (minus a y)) (h.trans top.right)
  change Trace _ (.ex N (isZero ((x.wk.subst (lift (fun v => .var (.there (s := N) v)))).atNum
    (plus (i.wk.subst (lift (fun v => .var (.there (s := N) v)))).succ (.var .here)))))
  rw [Term.wk_subst,Term.wk_subst]
  exact t

theorem Available.bridge (s : Available H) (u : Var Γ F) :
    Trace H (.imp (clauses u) (requirements u)) := by
  apply Trace.intro
  refine .conj top.left ?_
  apply Trace.gen
  let J := up (clauses u::H) R
  let x : Term (R::Γ) R := .var .here
  let a := mem (.var (.there u)) x
  apply Trace.intro
  apply Trace.gen
  have w : Trace (up (a::J) N) (clauses (.there (.there u))) :=
    .hyp (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩),rfl⟩)
  have m : Trace (up (a::J) N) (mem (.var (.there (.there u))) x.wk) :=
    .hyp (List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩)
  have k : Available (up (a::J) N) := (((s.add (p := clauses u)).wk R).add).wk N
  exact k.offset_tail x.wk (.var .here) (.spec (.var .here) (.mp (.spec x.wk w.right) m))

theorem Available.strict_certificate (s : Available H) (u : Var Γ F) :
    Trace H (.imp (clauses u) (.imp (choice 1 (matrix u)) (.ex F (searches .here)))) := by
  have c : ∀ J : List (Form Γ), Trace J (conditional u) := by
    intro J
    induction J with
    | nil => exact certificate u
    | cons p J ih => exact ih.add
  exact .intro (.mp (c _) (.mp (s.bridge u).add top))

/-- A single instance of quantifier-free choice, outside the trace. -/
theorem strict_tail_search : BasicProof (stock []) Search.two := by
  apply Proof.gen
  have w : Available (stock []) := List.Subset.refl _
  apply Proof.intro
  exact .mp (.mp ((w.wk F).strict_certificate .here).basic.add Fc.first)
    (.ac _ (.inr (matrix_qf _)))

end Idempotent_Ultrafilters.Higher.Fc.Minimal
