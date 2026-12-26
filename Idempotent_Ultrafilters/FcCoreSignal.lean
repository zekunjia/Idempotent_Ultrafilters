module

public import Idempotent_Ultrafilters.FcSearch

/-! # Offsets expressed by the degree-two recursor -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace SmallSearch

open Ty Term Search

variable {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

def increment : Term Γ (low 2) := constant 0 (.prim 0 Nat.succ Primrec.succ)

def plus (i j : Term Γ N) := iter i increment j

theorem plus_zero (i : Term Γ N) : BasicProof H (.eq (plus i zero) i) :=
  .defining (.recZero _ _)

theorem plus_succ (i j : Term Γ N) : BasicProof H (.eq (plus i j.succ) (plus i j).succ) := by
  have e : BasicProof H (.eq (app 0 R increment j) (.prim 0 Nat.succ Primrec.succ)) :=
    .defining (.const _ _)
  exact (Proof.defining (.recStep i increment j)).trans (e.fn (n := 0) (t := N) _)

def later (x : Term Γ R) (i : Term Γ N) : Form Γ :=
  .ex N (isZero (x.wk.atNum (plus i.wk.succ (.var .here))))

def requirements (u : Var Γ F) : Form Γ :=
  let x : Term (R::Γ) R := .var .here
  let U : Term (R::Γ) F := .var (.there u)
  .and (.all R ((mem U x).or (mem U (bar x))))
    (.all R (.imp (mem U x) (.all N (later x.wk (.var .here)))))

theorem find (h : BasicProof H (requirements u)) (x : Term Γ R)
    (hx : BasicProof H (mem (.var u) x)) (i : Term Γ N) : BasicProof H (later x i) := by
  have e : BasicProof H (.ex N (isZero ((x.wk.wk.subst (lift (plug i))).atNum
      (plus i.wk.succ (.var .here))))) := .spec i (.mp (.spec x h.right) hx)
  rw [drop_middle] at e
  exact e

theorem persist (i : Var Γ N) (hi : isZero (atNum (.var v) (.var i)) ∈ H) :
    BasicProof H (.all N (isZero ((scan (.var (.there v))).atNum
      (plus (succ (.var (.there i))) (.var .here))))) := by
  let f : Term (N::Γ) R := .var (.there v)
  let j : Term (N::Γ) N := .var (.there i)
  let k : Term (N::Γ) N := .var .here
  let p := isZero ((scan f).atNum (plus j.succ k))
  apply Proof.induction p (.inr (.matrix (.eq _ _)))
  · exact ((plus_zero (succ (.var i))).arg (n := 0) (t := N) (scan (.var v))).trans
      (scan_first (f := .var v) (n := .var i) (.hyp hi))
  · exact ((plus_succ j.succ k).arg (n := 0) (t := N) (scan f)).trans
      (scan_later (f := f) (n := plus j.succ k) first)

theorem eliminate (r : BasicProof H (requirements u)) (d : BasicProof H (detected u v)) :
    BasicProof H (hasZero v) := by
  apply Proof.classical
  have e := find (H := (hasZero v).neg::H) r.add (scan (.var v)) d.add zero
  apply Proof.obtain e
  have h : (hasZero (.there (s := N) v)).neg ∈ up ((hasZero v).neg::H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩
  have t := (never_zero (rules := .elementary) _ h).spec (plus zero.succ (.var .here))
  exact .mp one_ne_zero (t.sym.add.trans first)

theorem detect (r : BasicProof H (requirements u)) (i : Var Γ N)
    (hi : isZero (atNum (.var v) (.var i)) ∈ H) : BasicProof H (detected u v) := by
  apply Proof.classical
  have o : BasicProof ((detected u v).neg :: H) (mem (.var u) (bar (scan (.var v)))) :=
    .mp (.spec (scan (.var v)) r.left.add) first
  apply Proof.obtain (find r.add _ o (.var i))
  have hv : isZero (atNum (.var (.there (s := N) v)) (.var (.there i))) ∈
      up ((detected u v).neg :: H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ hi,rfl⟩
  exact barred (x := scan (.var (.there v)))
    (k := plus (succ (.var (.there i))) (.var .here)) ((persist _ hv).spec (.var .here)).add first

theorem signal_correct (r : requirements u ∈ H) (v : Var Γ R) :
    BasicProof H ((detected u v).iff (hasZero v)) := by
  refine .conj (.intro (eliminate (Proof.add (.hyp r)) first)) ?_
  apply Proof.intro
  apply Proof.obtain first
  have p : requirements (.there (s := N) u) ∈ up (hasZero v::H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ r,rfl⟩
  exact detect (v := .there v) (Proof.add (.hyp p)) .here (List.mem_cons_self ..)

theorem search (u : Var Γ F) (r : requirements u ∈ H) :
    BasicProof H (.ex F (searches .here)) := by
  apply from_tracking u
  apply Proof.gen
  exact signal_correct (u := .there u) (List.mem_map.mpr ⟨_,r,rfl⟩) .here

end SmallSearch

end Idempotent_Ultrafilters.Higher.Fc
