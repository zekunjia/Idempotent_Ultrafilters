module

public import Idempotent_Ultrafilters.LambdaLowSubst
public import Idempotent_Ultrafilters.LambdaLowAxioms
public import Idempotent_Ultrafilters.LambdaLowBasic
public import Idempotent_Ultrafilters.LambdaLowErase
public import Idempotent_Ultrafilters.LambdaNormal

/-! # Conservativity for number, real and functional quantification -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Low

variable {rules : ArithmeticRules}

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Filter Henkin

variable {C : Diagram (logic rules)}

variable {H : List (Form Γ)} {p : Form Γ} {e : Assignment C.tower Γ}

private theorem force_cons (b : Force C e p) (a : ∀ q ∈ H, Force C e q) :
    ∀ q ∈ p::H, Force C e q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact b
  exact a q h

private theorem force_up (a : ∀ q ∈ H, Force C e q) (x : Thread C.tower σ) :
    ∀ q ∈ up H σ, Force C (Assignment.cons x e) q := by
  intro q h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact (force_wk z x).mpr (a z hz)

theorem valid (d : Proof false H p rules) (r : Related C e e) (a : ∀ q ∈ H, Force C e q) :
    Force C e p := by
  induction d with
  | hyp h => exact a _ h
  | intro _ ih => exact fun b => ih r (force_cons b a)
  | mp _ _ ih jh => exact ih r a (jh r a)
  | classical _ ih => exact Classical.byContradiction fun b => ih r (force_cons b a)
  | conj _ _ ih jh => exact ⟨ih r a,jh r a⟩
  | left _ ih => exact (ih r a).1
  | right _ ih => exact (ih r a).2
  | gen _ ih => exact fun x hx => ih (r.cons hx) (force_up a x)
  | spec x _ ih => exact (force_inst _ x).mpr (ih r a _ (r.val x))
  | witness x _ ih => exact ⟨_,r.val x,(force_inst _ x).mp (ih r a)⟩
  | obtain _ _ ih jh =>
    obtain ⟨x,hx,b⟩ := ih r a
    exact (force_wk _ x).mp (jh (r.cons hx) (force_cons b (force_up a x)))
  | refl x => exact (force_equal r x x).mpr (r.val x)
  | @replace _ _ _ _ x y p _ _ ih jh =>
    have b := (force_equal r x y).mp (ih r a)
    exact (force_inst p y).mpr ((Related.force (r.cons b) p).mp ((force_inst p x).mp (jh r a)))
  | defining b => exact (force_equal r _ _).mpr (equation_link r b)
  | nonzero x => exact force_nonzero x
  | injective x y => exact force_injective x y
  | induction p h _ _ ih jh =>
    exact force_induction (h.resolve_left (by decide)) (ih r a) fun x hx =>
      jh (r.cons (Link.of_small (.inl rfl) x)) (force_cons hx (force_up a x))
  | ac p _ b =>
    obtain ⟨rfl,q⟩ := b.resolve_left (by decide)
    exact force_choice q

theorem conserve (ctx : ∀ σ ∈ Γ, Small σ)
    (localHyp : ∀ q ∈ H, LocalForm q) (loc : LocalForm p) (d : Proof false H p rules) :
    Derive rules H p := by
  apply (logic rules).complete
  intro D e a
  apply loc.force.mp
  exact valid d (fun v => Link.of_small (ctx _ v.in_context) _) fun q h =>
    (localHyp q h).force.mpr (a q h)

theorem conservative (ctx : ∀ σ ∈ Γ, Small σ)
    (localHyp : ∀ q ∈ H, LocalForm q) (loc : LocalForm p) :
    Proof false H p rules ↔ Derive rules H p :=
  ⟨conserve ctx localHyp loc, Derive.toProves⟩

end Idempotent_Ultrafilters.Higher.Lambda.Low
