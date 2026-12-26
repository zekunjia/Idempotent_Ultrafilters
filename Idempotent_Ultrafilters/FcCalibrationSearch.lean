module

public import Idempotent_Ultrafilters.FcCoreSearch
public import Idempotent_Ultrafilters.FcProgramTests

/-! # Search from the ordinary free-functional sentence using numerical programs

The offset test used by recursive bounded search agrees with the strict
order test in every deciding chain satisfying the program definitions,
including chains whose natural numbers are nonstandard.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Henkin Henkin.Chain Ty
open PRCode (Vocabulary)

variable {V : Vocabulary} {C : Chain .elementary} {Γ : Ctx}

private def offset (C : Chain .elementary) (x : C.Num) : Elem C R :=
  apply C 2 R (apply C 0 (arr 2 R) (C.val C.emptyAssignment .recursor) x)
    (C.val C.emptyAssignment SmallSearch.increment)

private theorem offset_zero (x : C.Num) : apply C 0 N (offset C x) C.zero = x := by
  obtain ⟨i,rfl⟩ := embed_surjective C N x
  let e : Assignment C.tower [N] := Assignment.cons i C.emptyAssignment
  exact holds_eq.mp (proof (e := e) (SmallSearch.plus_zero (H := []) (.var .here)) (by simp))

private theorem offset_next (x y : C.Num) :
    apply C 0 N (offset C x) (C.succ y) = C.succ (apply C 0 N (offset C x) y) := by
  obtain ⟨i,rfl⟩ := embed_surjective C N x
  obtain ⟨j,rfl⟩ := embed_surjective C N y
  let e : Assignment C.tower [N,N] := Assignment.cons i (Assignment.cons j C.emptyAssignment)
  exact holds_eq.mp (proof (e := e)
    (SmallSearch.plus_succ (H := []) (.var .here) (.var (.there .here))) (by simp))

private theorem compare_real (x y : Elem C R)
    (z : apply C 0 N x C.zero = apply C 0 N y C.zero)
    (s : ∀ i, apply C 0 N x i = apply C 0 N y i →
      apply C 0 N x (C.succ i) = apply C 0 N y (C.succ i)) :
    ∀ i, apply C 0 N x i = apply C 0 N y i := by
  obtain ⟨a,rfl⟩ := embed_surjective C R x
  obtain ⟨b,rfl⟩ := embed_surjective C R y
  let e : Assignment C.tower [R,R] := Assignment.cons a (Assignment.cons b C.emptyAssignment)
  let p : Form [N,R,R] := .eq (Term.atNum (.var (.there .here)) (.var .here))
    (Term.atNum (.var (.there (.there .here))) (.var .here))
  let q : Form [R,R] := .all N (.imp p (p.subst advance))
  have d : BasicProof [] (.imp (p.inst (.num 0)) (.imp q (.all N p))) := by
    apply Proof.intro
    apply Proof.intro
    apply Proof.induction p (.inr (.matrix (.eq _ _))) first.add
    exact .mp (Proof.atNew first).add first
  have base : C.Holds e (p.inst (.num 0)) := holds_eq.mpr z
  have step : C.Holds e q := holds_all.mpr fun i =>
    holds_imp.mpr fun h => holds_eq.mpr (s (embed C i) (holds_eq.mp h))
  have w := holds_all.mp (holds_imp.mp (holds_imp.mp (proof d (by simp)) base) step)
  intro k
  obtain ⟨j,rfl⟩ := embed_surjective C N k
  exact holds_eq.mp (w j)

variable (d : Valid V (ops C)) (k : V.Core)

include k in
private theorem Valid.offset_eq (x y : C.Num) :
    apply C 0 N (offset C x) y = d.model.plus x y := by
  have add : C.binary Primrec.nat_add = d.model.plus := d.implements.as_add k
  rw [← add]
  apply compare_real (offset C x) (apply C 0 R (C.bin Primrec.nat_add) x)
  · change _ = C.binary Primrec.nat_add x _
    rw [offset_zero,add]
    exact (d.model.plus_zero x).symm
  intro i b
  change _ = C.binary Primrec.nat_add x (C.succ i)
  change _ = C.binary Primrec.nat_add x i at b
  rw [offset_next,b,add]
  exact (d.model.plus_succ x i).symm

include d k in
theorem Valid.above_iff (e : Assignment C.tower Γ) (x : Term Γ R) (i : Term Γ N) :
    C.Holds e (Search.above x i) ↔ C.Holds e (SmallSearch.later x i) := by
  let X := C.val e x
  let j := C.val e i
  have sub : C.binary Primrec.nat_sub = d.model.minus := d.implements.as_sub k
  have l : C.Holds e (Search.above x i) ↔
      ∃ m, d.model.Lt j m ∧ apply C 0 N X m = C.zero := by
    rw [Search.above,holds_ex,(embed_surjective C N).exists]
    apply exists_congr
    intro m
    rw [holds_and,holds_neg,holds_isZero,holds_isZero]
    change (C.binary Primrec.nat_sub (embed C m) (C.val (Assignment.cons m e) i.wk) ≠ C.zero ∧
      apply C 0 N (C.val (Assignment.cons m e) x.wk) (embed C m) = C.zero) ↔ _
    erw [val_wk,val_wk,sub]
    rfl
  have r : C.Holds e (SmallSearch.later x i) ↔
      ∃ m, apply C 0 N X (d.model.plus (d.model.succ j) m) = C.zero := by
    rw [SmallSearch.later,holds_ex,(embed_surjective C N).exists]
    apply exists_congr
    intro m
    rw [holds_isZero]
    change apply C 0 N (C.val (Assignment.cons m e) x.wk)
      (apply C 0 N (offset C (C.succ (C.val (Assignment.cons m e) i.wk))) (embed C m)) = C.zero ↔ _
    erw [val_wk,val_wk,d.offset_eq k]
    rfl
  rw [l,r]
  constructor
  · rintro ⟨m,hm,z⟩
    obtain ⟨n,hn⟩ := (d.arithmetic.le_iff ..).mp ((d.arithmetic.succ_le ..).mpr hm)
    exact ⟨n,by rwa [hn]⟩
  · rintro ⟨m,a⟩
    exact ⟨_,(d.arithmetic.succ_le ..).mp (d.arithmetic.le_plus _ m),a⟩

include d k in
theorem Valid.requirements_iff (e : Assignment C.tower Γ) (u : Var Γ F) :
    C.Holds e (Search.clauses u) ↔ C.Holds e (SmallSearch.requirements u) := by
  rw [Search.clauses,SmallSearch.requirements,holds_and,holds_and,holds_all
    (p := Form.imp _ _),holds_all (p := Form.imp _ _)]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro x
  rw [holds_imp,holds_imp,holds_all,holds_all]
  exact imp_congr Iff.rfl (forall_congr' fun _ => d.above_iff k _ _ _)

theorem search (k : V.Core) : Proves V searchSentence := by
  apply prove
  intro C d
  rw [searchSentence,holds_all]
  intro u
  apply holds_imp.mpr
  intro h
  let e : Assignment C.tower [F] := Assignment.cons u C.emptyAssignment
  have f : C.Holds e (Search.clauses .here) :=
    holds_and.mpr ⟨(holds_and.mp h).1,
      (holds_and.mp (holds_and.mp (holds_and.mp (holds_and.mp h).2).2).2).1⟩
  have a := (d.requirements_iff k e .here).mp f
  exact proof (e := e) (SmallSearch.search .here (H := [SmallSearch.requirements .here])
    (List.mem_cons_self ..))
    (by simpa only [List.mem_singleton,forall_eq] using a)

end Idempotent_Ultrafilters.Higher.Fc.Programs
