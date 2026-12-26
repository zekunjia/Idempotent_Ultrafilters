module

public import Idempotent_Ultrafilters.LambdaCoreSignal

/-! # Detecting a zero with only recursion and quantifier-free induction -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {u : Var Γ F} {v : Var Γ R}

theorem persist (i : Var Γ N) (hi : isZero (app (.var v) (.var i)) ∈ H) :
    Bare H (.all N (isZero ((scan (.var (.succ v))).app
      (add (.succ (.var (.succ i))) (.var .zero))))) := by
  let f : Term (N::Γ) R := .var (.succ v)
  let j : Term (N::Γ) N := .var (.succ i)
  let k : Term (N::Γ) N := .var .zero
  let p := isZero ((scan f).app (add j.succ k))
  apply Proof.induction p (.inr (.eq _ _))
  · exact ((add_zero (.succ (.var i))).arg (scan (.var v))).trans
      (scan_first (f := .var v) (n := .var i) (.hyp hi))
  · exact ((add_succ j.succ k).arg (scan f)).trans
      (scan_later (f := f) (n := add j.succ k) first)

theorem eliminate (r : Bare H (requirements u)) (d : Bare H (detected u v)) :
    Bare H (hasZero v) := by
  apply Proof.classical
  have e := find (H := (hasZero v).neg::H) r.add (scan (.var v)) d.add zero
  apply Proof.obtain e
  have h : (hasZero (.succ (τ := N) v)).neg ∈ up ((hasZero v).neg::H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩
  have t := (never_zero (rules := .recursion) _ h).spec (add one (.var .zero))
  exact .mp (.nonzero zero) (t.sym.add.trans first)

set_option maxHeartbeats 750000 in
theorem detect (r : Bare H (requirements u)) (i : Var Γ N)
    (hi : isZero (app (.var v) (.var i)) ∈ H) : Bare H (detected u v) := by
  apply Proof.classical
  have o : Bare ((detected u v).neg :: H) (mem (.var u) (opposite (scan (.var v)))) :=
    .mp (.spec (scan (.var v)) r.left.add) first
  apply Proof.obtain (find r.add _ o (.var i))
  have hv : isZero (app (.var (.succ (τ := N) v)) (.var (.succ i))) ∈
      up ((detected u v).neg :: H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ hi,rfl⟩
  exact opposite_barred (x := scan (.var (.succ v)))
    (k := add (.succ (.var (.succ i))) (.var .zero)) ((persist _ hv).spec (.var .zero)).add first

theorem signal_correct (r : requirements u ∈ H) (v : Var Γ R) :
    Bare H ((detected u v).iff (hasZero v)) := by
  refine .conj (.intro (eliminate (Proof.add (.hyp r)) first)) ?_
  apply Proof.intro
  apply Proof.obtain first
  have p : requirements (.succ (τ := N) u) ∈ up (hasZero v::H) N :=
    List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ r,rfl⟩
  exact detect (v := .succ v) (Proof.add (.hyp p)) .zero (List.mem_cons_self ..)

theorem search (u : Var Γ F) (r : requirements u ∈ H) :
    Bare H (.ex F (searches .zero)) := by
  apply from_tracking u
  apply Proof.gen
  exact signal_correct (u := .succ u) (List.mem_map.mpr ⟨_,r,rfl⟩) .zero

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
