module

public import Idempotent_Ultrafilters.LambdaPredTransfer

/-!
# Compositional use of quantifier-free transfer

The left side of a certificate describes arithmetic on a variable tuple of
natural numbers. The right side uses a fixed tuple in the Henkin model.
The witnessing syntax is hidden, so a proof may be assembled one operation
at a time and then applied to an ordinary universally valid statement.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

def Computes (C : Frame) (y : ℕ → C.Num) (f : (ℕ → ℕ) → ℕ) (a : C.Num) :=
  ∃ p : Pure, (∀ x, p.val x = f x) ∧ C.calc y p = a

def Preserves (C : Frame) (y : ℕ → C.Num) (P : (ℕ → ℕ) → Prop) (A : Prop) :=
  ∃ φ : RelFormula, (∀ x, φ.val x ↔ P x) ∧ (φ.holds C y ↔ A)

variable {C : Frame} {y : ℕ → C.Num}
  {f g : (ℕ → ℕ) → ℕ} {a b : C.Num} {P Q : (ℕ → ℕ) → Prop} {A B : Prop}

namespace Computes

theorem var (C : Frame) (y : ℕ → C.Num) (i : ℕ) : C.Computes y (fun x => x i) (y i) :=
  ⟨.var i,fun _ => rfl,rfl⟩

theorem zero (C : Frame) (y : ℕ → C.Num) : C.Computes y (fun _ => 0) C.zero :=
  ⟨.zero,fun _ => rfl,rfl⟩

theorem num (C : Frame) (y : ℕ → C.Num) (n : ℕ) :
    C.Computes y (fun _ => n) (C.numeral n) :=
  ⟨.num n,fun _ => Pure.val_num _ _,C.calc_num y n⟩

theorem congr (hf : C.Computes y f a) (d : ∀ x, f x = g x) (e : a = b) :
    C.Computes y g b := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨p,fun x => (hp x).trans (d x),ep.trans e⟩

theorem succ (hf : C.Computes y f a) : C.Computes y (fun x => Nat.succ (f x)) (C.succ a) := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨.succ p,fun x => congrArg Nat.succ (hp x),congrArg C.succ ep⟩

theorem unary (hf : C.Computes y f a) {u : ℕ → ℕ} (hu : Primrec u) :
    C.Computes y (fun x => u (f x)) (C.unary hu a) := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨.prim hu p,fun x => congrArg u (hp x),congrArg (C.unary hu) ep⟩

theorem binary (hf : C.Computes y f a) (hg : C.Computes y g b) {u : ℕ → ℕ → ℕ}
    (hu : Primrec₂ u) : C.Computes y (fun x => u (f x) (g x)) (C.binary hu a b) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨.bin hu p q,fun x => congrArg₂ u (hp x) (hq x),congrArg₂ (C.binary hu) ep eq⟩

theorem eq (hf : C.Computes y f a) (hg : C.Computes y g b) :
    C.Preserves y (fun x => f x = g x) (a = b) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨.eq p q,fun x => by rw [RelFormula.val,hp,hq],by rw [RelFormula.holds,ep,eq]⟩

end Computes

namespace Preserves

theorem congr (h : C.Preserves y P A) (d : ∀ x, P x ↔ Q x) (e : A ↔ B) :
    C.Preserves y Q B := by
  obtain ⟨p,hp,ep⟩ := h
  exact ⟨p,fun x => (hp x).trans (d x),ep.trans e⟩

theorem neg (h : C.Preserves y P A) : C.Preserves y (fun x => ¬ P x) (¬ A) := by
  obtain ⟨p,hp,ep⟩ := h
  exact ⟨.neg p,fun x => not_congr (hp x),not_congr ep⟩

theorem and (h : C.Preserves y P A) (k : C.Preserves y Q B) :
    C.Preserves y (fun x => P x ∧ Q x) (A ∧ B) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨.and p q,fun x => and_congr (hp x) (hq x),and_congr ep eq⟩

theorem or (h : C.Preserves y P A) (k : C.Preserves y Q B) :
    C.Preserves y (fun x => P x ∨ Q x) (A ∨ B) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨.or p q,fun x => or_congr (hp x) (hq x),or_congr ep eq⟩

theorem imp (h : C.Preserves y P A) (k : C.Preserves y Q B) :
    C.Preserves y (fun x => P x → Q x) (A → B) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨.imp p q,fun x => imp_congr (hp x) (hq x),imp_congr ep eq⟩

theorem iff (h : C.Preserves y P A) (k : C.Preserves y Q B) :
    C.Preserves y (fun x => P x ↔ Q x) (A ↔ B) := by
  obtain ⟨p,hp,ep⟩ := h
  obtain ⟨q,hq,eq⟩ := k
  exact ⟨.iff p q,fun x => iff_congr (hp x) (hq x),iff_congr ep eq⟩

theorem valid (h : C.Preserves y P A) (d : ∀ x, P x) : A := by
  obtain ⟨p,hp,ep⟩ := h
  exact ep.mp (p.transfer (fun x => (hp x).mpr (d x)) C y)

end Preserves

theorem Computes.le (hf : C.Computes y f a) (hg : C.Computes y g b) :
    C.Preserves y (fun x => f x ≤ g x) (C.binary Primrec.nat_sub a b = C.zero) :=
  ((hf.binary hg Primrec.nat_sub).eq (Computes.zero C y)).congr
    (fun _ => Nat.sub_eq_zero_iff_le) Iff.rfl

theorem Computes.lt (hf : C.Computes y f a) (hg : C.Computes y g b) :
    C.Preserves y (fun x => f x < g x) (C.binary Primrec.nat_sub b a ≠ C.zero) :=
  (hg.le hf).neg.congr (fun _ => not_le) Iff.rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
