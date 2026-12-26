module

public import Idempotent_Ultrafilters.LambdaLogic
public import Idempotent_Ultrafilters.LambdaTransport

/-!
# Logical rules used for the construction of deciding diagrams

Decisions can be requested for any formula. Fresh witnesses require
the quantified sort to be allowed by the logic. In particular neither
the substitution rule nor consistency of a world requires that all the
sorts in the free-variable context be allowed for quantification.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

structure Logic where
  allow : Ty → Prop
  derives : {Γ : Ctx} → List (Form Γ) → Form Γ → Prop
  hyp : ∀ {Γ H} {p : Form Γ}, p ∈ H → derives H p
  intro : ∀ {Γ H} {p q : Form Γ}, derives (p::H) q → derives H (.imp p q)
  mp : ∀ {Γ H} {p q : Form Γ}, derives H (.imp p q) → derives H p → derives H q
  classical : ∀ {Γ H} {p : Form Γ}, derives (p.neg::H) .bot → derives H p
  conj : ∀ {Γ H} {p q : Form Γ}, derives H p → derives H q → derives H (.and p q)
  left : ∀ {Γ H} {p q : Form Γ}, derives H (.and p q) → derives H p
  right : ∀ {Γ H} {p q : Form Γ}, derives H (.and p q) → derives H q
  mono : ∀ {Γ H L} {p : Form Γ}, derives H p → H ⊆ L → derives L p
  subst : ∀ {Γ Δ H} {p : Form Γ}, derives H p → ∀ ρ : Subst Γ Δ,
    derives (H.map (fun q => q.subst ρ)) (p.subst ρ)
  gen : ∀ {Γ H t} {p : Form (t::Γ)}, allow t → derives (up H t) p → derives H (.all t p)
  spec : ∀ {Γ H t} {p : Form (t::Γ)}, allow t → ∀ x : Term Γ t,
    derives H (.all t p) → derives H (p.inst x)
  witness : ∀ {Γ H t} {p : Form (t::Γ)}, allow t → ∀ x : Term Γ t,
    derives H (p.inst x) → derives H (.ex t p)
  obtain : ∀ {Γ H t} {q : Form Γ} {p : Form (t::Γ)}, allow t →
    derives H (.ex t p) → derives (p::up H t) q.wk → derives H q

/-- The original restricted proof system permits quantification at every sort. -/
abbrev allLogic (rules : ArithmeticRules := .indexed) : Logic where
  allow _ := True
  derives H p := Proof false H p rules
  hyp := Proof.hyp
  intro := Proof.intro
  mp := Proof.mp
  classical := Proof.classical
  conj := Proof.conj
  left := Proof.left
  right := Proof.right
  mono := Proof.mono
  subst := Proof.subst
  gen _ := Proof.gen
  spec _ := Proof.spec
  witness _ := Proof.witness
  obtain _ := Proof.obtain

namespace Logic

variable (S : Logic) {Γ : Ctx} {H : List (Form Γ)} {p q : Form Γ} {t : Ty}

theorem first : S.derives (p::H) p := S.hyp (List.mem_cons_self ..)

theorem add (d : S.derives H p) : S.derives (q::H) p :=
  S.mono d (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem explode (d : S.derives H .bot) : S.derives H p := S.classical (S.add d)

theorem notEx {p : Form (t::Γ)} (ht : S.allow t) :
    S.derives H ((Form.ex t p.neg).neg.iff (.all t p)) := by
  apply S.conj
  · apply S.intro
    apply S.gen ht
    apply S.classical
    change S.derives (p.neg::(Form.ex t p.neg).wk.neg::up H t) .bot
    apply S.mp (S.add S.first)
    change S.derives _ (.ex t (p.neg.subst (Subst.lift (fun v => .var (Var.succ (τ := t) v)))))
    apply S.witness ht (.var .zero)
    rw [Form.inst_up]
    exact S.first
  · apply S.intro
    apply S.intro
    apply S.obtain ht S.first
    change S.derives (p.neg::(Form.ex t p.neg).wk::(Form.all t p).wk::up H t) .bot
    apply S.mp S.first
    have a : S.derives (p.neg::(Form.ex t p.neg).wk::(Form.all t p).wk::up H t)
        (.all t (p.subst (Subst.lift (fun v => .var (Var.succ (τ := t) v))))) :=
      S.add (S.add S.first)
    have b := S.spec ht (.var .zero) a
    rwa [Form.inst_up] at b

end Logic

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
