module

public import Idempotent_Ultrafilters.LambdaSigmaTest
public import Idempotent_Ultrafilters.LambdaScalarChoice

/-! # A selecting numerical function on pairs of stages and witnesses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Chain} {p : Form (N::N::Γ)} {e : Assignment C.tower Γ}

theorem select_step (q : QF p)
    (d : ∀ i, (∃ y, pairTest e p i y) → ∃ y, pairTest e p (C.succ i) y) :
    ∃ g : Elem C R, ∀ i y, pairTest e p i y →
      pairTest e p (C.succ i) (apply C g (C.frame.pair i y)) := by
  have t : QF (transition p) := .imp (q.subst _) (q.subst _)
  have choose := holds_choice.mp (proof (e := e) (scalar_choice t) (by simp))
  obtain ⟨g,hg⟩ := choose fun z => by
    by_cases h : pairTest e p (C.frame.left (embed C z)) (C.frame.right (embed C z))
    · obtain ⟨y,b⟩ := d _ ⟨_,h⟩
      obtain ⟨w,rfl⟩ := embed_surjective C N y
      exact ⟨w,(transition_iff p z w).mpr fun _ => b⟩
    · exact ⟨e.eval .zero,(transition_iff p z _).mpr fun a => (h a).elim⟩
  refine ⟨embed C g,fun i y => ?_⟩
  let z := repr C (C.frame.pair i y)
  have k := (transition_iff p z _).mp (hg z)
  change pairTest e p (C.frame.left (embed C z)) (C.frame.right (embed C z)) →
    pairTest e p (C.succ (C.frame.left (embed C z))) (apply C (embed C g) (embed C z)) at k
  simpa only [z,embed_repr,Frame.left_pair,Frame.right_pair] using k

noncomputable def advanceThread (C : Chain) (g : Elem C R) : Elem C (N ⇒ₜ R) :=
  let e : Assignment C.tower [R] := Assignment.cons (repr C g) C.emptyAssignment
  let t : Term [N,N,R] N := .app (.var (.succ (.succ .zero)))
    (.app (.app (.bin Primrec₂.natPair) (.var (.succ .zero))) (.var .zero))
  C.val e t.lam.lam

theorem advanceThread_app (g : Elem C R) (i y : C.Num) :
    apply C (apply C (C.advanceThread g) i) y = apply C g (C.frame.pair i y) := by
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  obtain ⟨b,rfl⟩ := embed_surjective C N y
  rw [advanceThread,val_lam,val_lam]
  change apply C (embed C (repr C g)) (C.frame.pair (embed C a) (embed C b)) = _
  rw [embed_repr]

theorem follow_iff (g : Elem C R) (i : C.Num) :
    instanceAt (Assignment.cons (repr C g) e) (p.subst (choose N)) i ↔
      pairTest e p i (apply C g i) := by
  rw [instanceAt,holds_subst]
  apply holds_congr
  intro t v
  match v with
  | .zero =>
    change apply C (embed C (repr C g)) (embed C (repr C i)) =
      embed C (repr C (apply C g i))
    rw [embed_repr,embed_repr,embed_repr]
  | .succ .zero => rfl
  | .succ (.succ _) => cases t <;> rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
