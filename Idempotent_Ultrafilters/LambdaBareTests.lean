module

public import Idempotent_Ultrafilters.LambdaBareCases

/-! # Polynomial predicates and induction on the internal numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

open Classical

def Chain.indicator (C : Chain .recursion) (p : Prop) : C.Num := if p then C.zero else C.one

@[simp] theorem Chain.indicator_zero (C : Chain .recursion) (p : Prop) :
    C.indicator p = C.zero ↔ p := by
  by_cases h : p <;> simp [indicator,h,C.one_ne_zero]

/-- The predicate is represented uniformly in the whole finite context. -/
def Checkable (C : Chain .recursion) (Γ : Ctx) (p : Args C Γ → Prop) :=
  Poly C Γ fun v => C.indicator (p v)

namespace Checkable

variable {p q : Args C Γ → Prop} {x y : Args C Γ → C.Num}

theorem of_test (hx : Poly C Γ x) (h : ∀ v, x v = C.zero ↔ p v) : Checkable C Γ p := by
  apply (hx.branch (.const C.zero) (.const C.one)).congr
  intro v
  unfold Chain.indicator
  split
  · next e => rw [(h v).mpr e,C.branch_zero]
  · next e => rw [C.branch_nonzero (mt (h v).mp e)]

theorem congr (hp : Checkable C Γ p) (h : ∀ v, p v ↔ q v) : Checkable C Γ q :=
  (show p = q from funext fun v => propext (h v)) ▸ hp

theorem const (P : Prop) : Checkable C Γ fun _ => P := Poly.const _

theorem wk (hp : Checkable C Γ p) : Checkable C (σ::Γ) fun v => p v.1 := Poly.wk hp

theorem and (hp : Checkable C Γ p) (hq : Checkable C Γ q) :
    Checkable C Γ fun v => p v ∧ q v :=
  of_test (Poly.plus hp hq) fun v => by rw [C.plus_eq_zero,C.indicator_zero,C.indicator_zero]

theorem neg (hp : Checkable C Γ p) : Checkable C Γ fun v => ¬ p v := by
  apply (Poly.branch hp (.const C.one) (.const C.zero)).congr
  intro v
  by_cases e : p v
  · simp [Chain.indicator,e]
  · simp [Chain.indicator,e,C.branch_nonzero C.one_ne_zero]

theorem imp (hp : Checkable C Γ p) (hq : Checkable C Γ q) :
    Checkable C Γ fun v => p v → q v :=
  (hp.and hq.neg).neg.congr fun _ => by tauto

theorem or (hp : Checkable C Γ p) (hq : Checkable C Γ q) :
    Checkable C Γ fun v => p v ∨ q v :=
  (hp.neg.imp hq).congr fun _ => by tauto

theorem iff (hp : Checkable C Γ p) (hq : Checkable C Γ q) :
    Checkable C Γ fun v => p v ↔ q v :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => by tauto

theorem ite (hp : Checkable C Γ p) (hx : Poly C Γ x) (hy : Poly C Γ y)
    [d : DecidablePred p] : Poly C Γ (fun v => if p v then x v else y v) := by
  apply (Poly.branch hp hx hy).congr
  intro v
  split
  · next e => rw [(C.indicator_zero _).mpr e,C.branch_zero]
  · next e => rw [C.branch_nonzero (mt (C.indicator_zero _).mp e)]

theorem induct {P : C.Num → Prop} (h : Checkable C [N] fun v => P v.2)
    (hz : P C.zero) (hs : ∀ i, P i → P (C.succ i)) : ∀ i, P i := by
  obtain ⟨f,_,hf⟩ := Poly.curry h
  have e (i : C.Num) : apply C (f ()) i = C.zero ↔ P i := by rw [hf () i,C.indicator_zero]
  exact fun i => (e i).mp (C.real_induction (f ()) ((e _).mpr hz)
    (fun j hj => (e _).mpr (hs j ((e _).mp hj))) i)

end Checkable

theorem Chain.compare_exists (C : Chain .recursion) :
    ∃ u : Elem C F, ∀ f : Elem C R,
      apply C u f = C.zero ↔ apply C f C.zero = apply C f C.one := by
  have a : C.Holds C.emptyAssignment (.ex F (CoreSearch.compares .zero)) :=
    proof (H := []) CoreSearch.comparator (by simp)
  obtain ⟨u,h⟩ := holds_ex.mp a
  refine ⟨embed C u,fun f => ?_⟩
  obtain ⟨w,rfl⟩ := embed_surjective C R f
  have e := holds_iff.mp (holds_all.mp h w)
  unfold Search.isZero CoreSearch.equalAt Search.one at e
  rw [holds_eq,holds_eq,val_app,val_app,val_app,val_succ] at e
  exact e

theorem Poly.eq {x y : Args C Γ → C.Num} (hx : Poly C Γ x) (hy : Poly C Γ y) :
    Checkable C Γ fun v => x v = y v := by
  obtain ⟨u,hu⟩ := C.compare_exists
  obtain ⟨g,hg,eg⟩ := (Poly.branch (Poly.last (σ := N)) hx.wk hy.wk).curry
  apply Checkable.of_test ((Poly.const u).app hg)
  intro v
  rw [hu,eg v C.zero,eg v C.one,C.branch_zero,C.branch_nonzero C.one_ne_zero]

theorem Poly.ne {x y : Args C Γ → C.Num} (hx : Poly C Γ x) (hy : Poly C Γ y) :
    Checkable C Γ fun v => x v ≠ y v := (hx.eq hy).neg

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
