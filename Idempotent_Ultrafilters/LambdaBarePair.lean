module

public import Idempotent_Ultrafilters.LambdaBareSum

/-!
# Internal pairing by repeated doubling

Start with an odd number carrying the second coordinate, then double it
once for each unit of the first coordinate. Injectivity uses induction
over internal numbers, with no standardness assumption. Search supplies
the two projections; no laws are needed outside the range of pairing.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

noncomputable section

variable {Γ : Ctx} {C : Chain .recursion} {x y : Args C Γ → C.Num}

namespace Chain

variable (C)

def double (x : C.Num) := C.plus x x

@[simp] theorem double_zero : C.double C.zero = C.zero := C.plus_zero _

theorem double_succ (x : C.Num) : C.double (C.succ x) = C.succ (C.succ (C.double x)) := by
  rw [double,succ_plus,plus_succ]
  rfl

def pair (x y : C.Num) := C.loop (C.succ (C.double y)) (fun _ z => C.double z) x

@[simp] theorem pair_zero (y : C.Num) : C.pair C.zero y = C.succ (C.double y) := C.loop_zero ..

theorem pair_succ (x y : C.Num) :
    C.pair (C.succ x) y = C.double (C.pair x y) :=
  C.loop_succ _ (f := fun _ z => C.double z) (Poly.last.plus Poly.last) _

end Chain

theorem Poly.double (hx : Poly C Γ x) : Poly C Γ fun v => C.double (x v) := hx.plus hx

theorem Poly.pair (hx : Poly C Γ x) (hy : Poly C Γ y) :
    Poly C Γ fun v => C.pair (x v) (y v) :=
  Poly.loop (f := fun _ _ z => C.double z) hy.double.succ Poly.last.double hx

variable [C.Selects]

namespace Chain

variable (C)

theorem double_laws (x y : C.Num) :
    (C.double x = C.double y → x = y) ∧ C.double x ≠ C.succ (C.double y) := by
  let P (x y : C.Num) := (C.double x = C.double y → x = y) ∧
    C.double x ≠ C.succ (C.double y)
  have d : Checkable C [N,N] fun v => P v.1.2 v.2 :=
    ((Poly.last.wk.double.eq Poly.last.double).imp (Poly.last.wk.eq Poly.last)).and
      (Poly.last.wk.double.ne Poly.last.double.succ)
  refine Checkable.induct (P := fun i => ∀ j, P i j)
    (Checkable.all (Γ := [N]) (P := fun v j => P v.2 j) d) ?_ ?_ x y
  · intro j
    exact ⟨fun h => ((C.plus_eq_zero j j).mp (h.symm.trans C.double_zero)).1.symm,
      fun h => C.succ_ne_zero _ (h.symm.trans C.double_zero)⟩
  intro i ih j
  unfold P
  rw [double_succ]
  rcases C.cases_num j with rfl|⟨j,rfl⟩
  · rw [double_zero]
    exact ⟨fun h => False.elim (C.succ_ne_zero _ h),
      fun h => C.succ_ne_zero _ (C.succ_inj h)⟩
  rw [double_succ]
  exact ⟨fun h => congrArg C.succ ((ih j).1 (C.succ_inj (C.succ_inj h))),
    fun h => (ih j).2 (C.succ_inj (C.succ_inj h))⟩

theorem pair_inj {a b i j : C.Num} (e : C.pair a b = C.pair i j) : a = i ∧ b = j := by
  let P (k l : C.Num) := C.pair k b = C.pair l j → k = l ∧ b = j
  have d : Checkable C [N,N] fun v => P v.1.2 v.2 :=
    ((Poly.last.wk.pair (.const b)).eq (Poly.last.pair (.const j))).imp
      ((Poly.last.wk.eq Poly.last).and (.const _))
  refine Checkable.induct (P := fun k => ∀ l, P k l)
    (Checkable.all (Γ := [N]) (P := fun v l => P v.2 l) d) ?_ ?_ a i e
  · intro l h
    rw [pair_zero] at h
    rcases C.cases_num l with rfl|⟨l,rfl⟩
    · rw [pair_zero] at h
      exact ⟨rfl,(C.double_laws _ _).1 (C.succ_inj h)⟩
    rw [pair_succ] at h
    exact False.elim ((C.double_laws _ _).2 h.symm)
  intro k ih l h
  rw [pair_succ] at h
  rcases C.cases_num l with rfl|⟨l,rfl⟩
  · rw [pair_zero] at h
    exact False.elim ((C.double_laws _ _).2 h)
  rw [pair_succ] at h
  obtain ⟨a',b'⟩ := ih l ((C.double_laws _ _).1 h)
  exact ⟨congrArg C.succ a',b'⟩

def fst (z : C.Num) := C.pick fun a => ∃ b, C.pair a b = z

def snd (z : C.Num) := C.pick fun b => ∃ a, C.pair a b = z

end Chain

private theorem first_test (hz : Poly C Γ x) :
    Checkable C (N::Γ) fun v => ∃ b, C.pair v.2 b = x v.1 :=
  Checkable.ex (Γ := N::Γ) (P := fun v b => C.pair v.2 b = x v.1)
    ((Poly.last.wk.pair Poly.last).eq hz.wk.wk)

private theorem second_test (hz : Poly C Γ x) :
    Checkable C (N::Γ) fun v => ∃ a, C.pair a v.2 = x v.1 :=
  Checkable.ex (Γ := N::Γ) (P := fun v a => C.pair a v.2 = x v.1)
    ((Poly.last.pair Poly.last.wk).eq hz.wk.wk)

theorem Poly.fst (hx : Poly C Γ x) : Poly C Γ fun v => C.fst (x v) :=
  Checkable.pick (P := fun v a => ∃ b, C.pair a b = x v) (first_test hx)

theorem Poly.snd (hx : Poly C Γ x) : Poly C Γ fun v => C.snd (x v) :=
  Checkable.pick (P := fun v b => ∃ a, C.pair a b = x v) (second_test hx)

namespace Chain

variable (C)

@[simp] theorem fst_pair (x y : C.Num) : C.fst (C.pair x y) = x := by
  obtain ⟨_,h⟩ := Checkable.pick_spec (p := fun a => ∃ b, C.pair a b = C.pair x y)
    (first_test (Poly.const _)) ⟨x,y,rfl⟩
  exact (C.pair_inj h).1

@[simp] theorem snd_pair (x y : C.Num) : C.snd (C.pair x y) = y := by
  obtain ⟨_,h⟩ := Checkable.pick_spec (p := fun b => ∃ a, C.pair a b = C.pair x y)
    (second_test (Poly.const _)) ⟨y,x,rfl⟩
  exact (C.pair_inj h).2

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
