module

public import Idempotent_Ultrafilters.LambdaCoreBooleans
public import Idempotent_Ultrafilters.LambdaCoreResults
public import Idempotent_Ultrafilters.LambdaScheme

/-! # Numerical comprehension using only the primitive term equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace CoreSearch

open Search Term

variable {H : List (Form Γ)} {a b : Term Γ N} {u m : Var Γ F} {p q : Form Γ}

open Compile

theorem compares_up (h : compares u ∈ H) (t : Ty) :
    compares (u.succ (τ := t)) ∈ up H t := List.mem_map.mpr ⟨_,h,rfl⟩

/-- Each numerical formula has a single numerical zero test, relative
to search and the comparison functional. Parameters may have any type. -/
theorem compile (hm : searches m ∈ H) (hu : compares u ∈ H) (hp : Numerical p) :
    ∃ t : Term Γ N, Bare H ((isZero t).iff p) := by
  induction hp with
  | eq x y => exact ⟨_,comparison _ hu x y⟩
  | bot => exact ⟨one,.conj (.nonzero zero) (.intro (explode first))⟩
  | imp _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih hm hu
    obtain ⟨y,hy⟩ := jh hm hu
    exact ⟨_,(implication x y).chain (hx.impIff hy)⟩
  | and _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih hm hu
    obtain ⟨y,hy⟩ := jh hm hu
    have a := (implication x (flip y)).chain (hx.impIff ((flip_iff y).chain hy.negIff))
    exact ⟨_,(flip_iff _).chain (a.negIff.chain (conjunction _ _))⟩
  | all _ ih =>
    obtain ⟨x,hx⟩ := ih (searches_up hm N) (compares_up hu N)
    have a := (flip_iff x).chain hx.negIff
    have e := (exLaw hm (flip x)).chain (Proof.exIff a)
    exact ⟨_,(flip_iff _).chain (e.negIff.chain Proof.notEx)⟩
  | ex _ ih =>
    obtain ⟨x,hx⟩ := ih (searches_up hm N) (compares_up hu N)
    exact ⟨_,(exLaw hm x).chain (Proof.exIff hx)⟩

theorem with_comparison (hm : searches m ∈ H) (hu : compares u ∈ H)
    {f : Form (N::Γ)} (hf : Numerical f) : Bare H (CA f) := by
  obtain ⟨x,hx⟩ := compile (searches_up hm N) (compares_up hu N) hf
  exact CA_intro f x.lam (.gen ((zeroIff x.newest).chain hx))

theorem comprehension (hm : searches m ∈ H) {f : Form (N::Γ)} (hf : Numerical f) :
    Bare H (CA f) := by
  apply Proof.obtain comparator
  rw [CA_wk]
  exact with_comparison (List.mem_cons_of_mem _ (searches_up hm F)) (u := .zero)
    (List.mem_cons_self ..) (hf.subst _)

theorem free_comprehension (hu : Bare H (freeness u))
    {f : Form (N::Γ)} (hf : Numerical f) : Bare H (CA f) := by
  have s : Bare H (.ex F (searches .zero)) :=
    .mp (.intro (search u (List.mem_cons_self ..))) hu.left
  apply Proof.obtain s
  rw [CA_wk]
  exact comprehension (m := .zero) (List.mem_cons_self ..) (hf.subst _)

end CoreSearch

end Idempotent_Ultrafilters.Higher.Lambda
