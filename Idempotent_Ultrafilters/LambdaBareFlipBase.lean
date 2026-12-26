module

public import Idempotent_Ultrafilters.LambdaBareDense

/-!
# Complementing binary observations after a prefix

The word coding need not be canonical. Complementing twice therefore
gives equivalent prefixes, not necessarily identical word codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

noncomputable section

variable {Γ : Ctx} {C : Chain .recursion} [C.Selects]

namespace Chain

variable (C)

open Classical in
def flipDigit (k i a : C.Num) :=
  if C.Lt i k then a else C.indicator (a ≠ C.zero)

def flipAfter (k : C.Num) (x : Elem C R) :=
  C.tab (fun i => C.flipDigit k i (apply C x i))

def flipWord (k p : C.Num) := C.block (C.flipAfter k (C.line p)) (C.fst p)

end Chain

namespace Poly

variable {k i a p : Args C Γ → C.Num} {x : Args C Γ → Elem C R}

open Classical in
theorem flipDigit (hk : Poly C Γ k) (hi : Poly C Γ i) (ha : Poly C Γ a) :
    Poly C Γ fun v => C.flipDigit (k v) (i v) (a v) :=
  (hi.lt hk).ite ha (ha.ne (.const _))

theorem flipAfter (hk : Poly C Γ k) (hx : Poly C Γ x) :
    Poly C Γ fun v => C.flipAfter (k v) (x v) :=
  Poly.tab (f := fun v i => C.flipDigit (k v) i (apply C (x v) i))
    (hk.wk.flipDigit Poly.last (hx.wk.app Poly.last))

theorem flipWord (hk : Poly C Γ k) (hp : Poly C Γ p) :
    Poly C Γ fun v => C.flipWord (k v) (p v) :=
  (hk.flipAfter hp.line).block hp.fst

end Poly

namespace Chain

variable (C)

theorem flipAfter_at (k : C.Num) (x : Elem C R) (i : C.Num) :
    apply C (C.flipAfter k x) i = C.flipDigit k i (apply C x i) :=
  Poly.eval (u := fun j => C.flipDigit k j (apply C x j))
    ((Poly.const _).flipDigit Poly.last ((Poly.const _).app Poly.last)) _

theorem flipAfter_before {k i : C.Num} (x : Elem C R) (h : C.Lt i k) :
    apply C (C.flipAfter k x) i = apply C x i := by
  rw [flipAfter_at,flipDigit,ite_eq_left h]

theorem flipAfter_tail {k i : C.Num} (x : Elem C R) (h : C.Le k i) :
    apply C (C.flipAfter k x) i = C.zero ↔ apply C x i ≠ C.zero := by
  rw [flipAfter_at,flipDigit,ite_eq_right (fun g => g.not_ge h),indicator_zero]

@[simp] theorem size_flipWord (k p : C.Num) : C.fst (C.flipWord k p) = C.fst p :=
  C.size_block ..

variable {C} {p q : C.Num} {x : Elem C R}

theorem Binary.flipAfter (h : C.Binary x) (k : C.Num) : C.Binary (C.flipAfter k x) := by
  intro i
  rw [flipAfter_at,flipDigit]
  split
  · exact h i
  · exact C.binary_indicator _

theorem Binary.flipAfter_twice (h : C.Binary x) (k : C.Num) :
    C.flipAfter k (C.flipAfter k x) = x := by
  apply Chain.funext
  intro i
  rw [flipAfter_at,flipAfter_at,flipDigit,flipDigit]
  split
  · rfl
  · rcases h i with a|a <;> simp [a,indicator,C.one_ne_zero]

theorem Fits.flipAfter (h : C.Fits p x) :
    C.Fits p (C.flipAfter (C.fst p) x) := by
  intro i hi
  rw [flipAfter_before _ _ hi,h i hi]

theorem Fits.flipWord (h : C.Fits p x) (k : C.Num) :
    C.Fits (C.flipWord k p) (C.flipAfter k x) := by
  intro i hi
  rw [size_flipWord] at hi
  have a := ((C.binary_line p).flipAfter k).fits (C.fst p) i (by rw [size_block]; exact hi)
  rw [flipAfter_at,line_at,h i hi] at a
  rw [flipAfter_at]
  exact a

theorem Grows.flipWord (h : C.Grows p q) (k : C.Num) :
    C.Grows (C.flipWord k p) (C.flipWord k q) :=
  ((h.fits (C.fits_line _)).flipWord k).grows ((C.fits_line _).flipWord k)
    (by rw [size_flipWord,size_flipWord]; exact h.1)

theorem grows_twice (C : Chain .recursion) [C.Selects] (k p : C.Num) :
    C.Grows p (C.flipWord k (C.flipWord k p)) := by
  have a := ((C.fits_line p).flipWord k).flipWord k
  rw [(C.binary_line p).flipAfter_twice k] at a
  exact (C.fits_line p).grows a (by rw [size_flipWord,size_flipWord]; exact C.le_refl _)

theorem Requirements.flipWord {A : C.Num → C.Num → Prop} (d : C.Requirements A)
    (k : C.Num) : C.Requirements fun i p => A i (C.flipWord k p) where
  test i p := d.test i ((Poly.const _).flipWord p)
  up i _ _ h g := d.up i h (g.flipWord k)
  dense i p := by
    obtain ⟨q,h,a⟩ := d.dense i (C.flipWord k p)
    exact ⟨C.flipWord k q,(C.grows_twice k p).trans (h.flipWord k),d.up i a (C.grows_twice k q)⟩

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
