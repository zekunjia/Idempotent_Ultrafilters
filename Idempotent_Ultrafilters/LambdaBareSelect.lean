module

public import Idempotent_Ultrafilters.LambdaBareTests

/-! # Choice of numbers by a polynomial search test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

namespace Chain

class Selects (C : Chain .recursion) : Prop where
  witness : ∃ u : Elem C F, ∀ f : Elem C R, (∃ i, apply C f i = C.zero) →
    apply C f (apply C u f) = C.zero

theorem selects {e : Assignment C.tower Γ} {u : Var Γ F}
    (h : C.Holds e (CoreSearch.requirements u)) : C.Selects := by
  have d : Bare [CoreSearch.requirements u] (.ex F (Search.searches .zero)) :=
    CoreSearch.search u (List.mem_cons_self ..)
  exact ⟨search_witness (holds_imp.mp (proof (.intro d) (by simp)) h)⟩

variable (C) [C.Selects]

def finder : Elem C F := (Selects.witness (C := C)).choose

def pick (p : C.Num → Prop) : C.Num :=
  apply C C.finder (C.tab (fun i => C.indicator (p i)))

end Chain

namespace Checkable

variable [C.Selects] {P : Args C Γ → C.Num → Prop}

theorem pick (h : Checkable C (N::Γ) fun v => P v.1 v.2) :
    Poly C Γ fun v => C.pick (P v) :=
  (Poly.const C.finder).app (Poly.tab (f := fun v i => C.indicator (P v i)) h)

theorem pick_spec {p : C.Num → Prop} (h : Checkable C [N] fun v => p v.2)
    (e : ∃ i, p i) : p (C.pick p) := by
  let f := C.tab (fun i => C.indicator (p i))
  have ev (i : C.Num) : apply C f i = C.zero ↔ p i := by
    unfold f
    rw [Poly.eval (u := fun k => C.indicator (p k)) h,C.indicator_zero]
  obtain ⟨i,hi⟩ := e
  exact (ev _).mp ((Chain.Selects.witness (C := C)).choose_spec f ⟨i,(ev _).mpr hi⟩)

theorem ex (h : Checkable C (N::Γ) fun v => P v.1 v.2) :
    Checkable C Γ fun v => ∃ i, P v i := by
  obtain ⟨f,hf,ef⟩ := Poly.curry h
  apply of_test (hf.app ((Poly.const C.finder).app hf))
  intro v
  have ev (i : C.Num) : apply C (f v) i = C.zero ↔ P v i := by
    rw [ef v i,C.indicator_zero]
  constructor
  · exact fun a => ⟨_,(ev _).mp a⟩
  · rintro ⟨i,hi⟩
    exact (Chain.Selects.witness (C := C)).choose_spec _ ⟨i,(ev _).mpr hi⟩

theorem all (h : Checkable C (N::Γ) fun v => P v.1 v.2) :
    Checkable C Γ fun v => ∀ i, P v i :=
  (ex (P := fun v i => ¬ P v i) h.neg).neg.congr fun _ => by simp

end Checkable

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
