module

public import Idempotent_Ultrafilters.LambdaBareWord

/-! # Binary prefixes and canonical branches -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain

variable (C)

def Binary (x : Elem C R) := ∀ i, apply C x i = C.zero ∨ apply C x i = C.one

def digit (p j : C.Num) := C.indicator (C.cell p j = C.zero)

def line (p : C.Num) := C.tab (C.digit p)

def Fits (p : C.Num) (x : Elem C R) :=
  ∀ i, C.Lt i (C.fst p) → C.digit p i = apply C x i

def Grows (p q : C.Num) := C.Le (C.fst p) (C.fst q) ∧
  ∀ i, C.Lt i (C.fst p) → C.digit p i = C.digit q i

end Chain

namespace Poly

variable {p q i : Args C Γ → C.Num} {x : Args C Γ → Elem C R}

theorem digit (hp : Poly C Γ p) (hi : Poly C Γ i) :
    Poly C Γ fun v => C.digit (p v) (i v) := (hp.cell hi).eq (.const _)

theorem line (hp : Poly C Γ p) : Poly C Γ fun v => C.line (p v) :=
  Poly.tab (f := fun v => C.digit (p v)) (hp.wk.digit Poly.last)

theorem fits (hp : Poly C Γ p) (hx : Poly C Γ x) :
    Checkable C Γ fun v => C.Fits (p v) (x v) :=
  Checkable.all (P := fun v j => C.Lt j (C.fst (p v)) →
    C.digit (p v) j = apply C (x v) j)
    ((Poly.last.lt hp.fst.wk).imp ((hp.wk.digit Poly.last).eq (hx.wk.app Poly.last)))

theorem grows (hp : Poly C Γ p) (hq : Poly C Γ q) :
    Checkable C Γ fun v => C.Grows (p v) (q v) :=
  (hp.fst.le hq.fst).and (Checkable.all (P := fun v j => C.Lt j (C.fst (p v)) →
    C.digit (p v) j = C.digit (q v) j)
    ((Poly.last.lt hp.fst.wk).imp ((hp.wk.digit Poly.last).eq (hq.wk.digit Poly.last))))

end Poly

namespace Chain

variable (C)

@[simp] theorem line_at (p i : C.Num) : apply C (C.line p) i = C.digit p i :=
  Poly.eval (u := C.digit p) ((Poly.const _).digit Poly.last) _

omit [C.Selects] in
theorem binary_indicator (P : Prop) : C.indicator P = C.zero ∨ C.indicator P = C.one := by
  unfold indicator
  split <;> simp

theorem binary_line (p : C.Num) : C.Binary (C.line p) :=
  fun i => by rw [line_at]; exact C.binary_indicator _

theorem fits_line (p : C.Num) : C.Fits p (C.line p) := fun _ _ => (C.line_at ..).symm

theorem grows_refl (p : C.Num) : C.Grows p p := ⟨C.le_refl _,fun _ _ => rfl⟩

variable {C} {p q r : C.Num} {x : Elem C R}

theorem Binary.fits (h : C.Binary x) (n : C.Num) : C.Fits (C.block x n) x := by
  intro i hi
  rw [size_block] at hi
  rw [digit,cell_block _ _ hi]
  rcases h i with e|e <;> simp [e,indicator,C.one_ne_zero]

theorem Grows.trans (h : C.Grows p q) (g : C.Grows q r) : C.Grows p r :=
  ⟨h.1.trans g.1,fun i hi => (h.2 i hi).trans (g.2 i (hi.trans_le h.1))⟩

theorem Grows.fits (h : C.Grows p q) (g : C.Fits q x) : C.Fits p x :=
  fun i hi => (h.2 i hi).trans (g i (hi.trans_le h.1))

theorem Fits.grows (h : C.Fits p x) (g : C.Fits q x) (a : C.Le (C.fst p) (C.fst q)) :
    C.Grows p q := ⟨a,fun i hi => (h i hi).trans (g i (hi.trans_le a)).symm⟩

theorem Fits.compare (h : C.Fits p x) (g : C.Fits q x) : C.Grows p q ∨ C.Grows q p :=
  (C.le_total _ _).imp (h.grows g) (g.grows h)

theorem Fits.longer (h : C.Fits p x) (b : C.Binary x) {n : C.Num} (l : C.Le (C.fst p) n) :
    C.Grows p (C.block x n) := h.grows (b.fits _) (by rw [size_block]; exact l)

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
