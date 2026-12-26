module

public import Idempotent_Ultrafilters.LambdaWord
public import Idempotent_Ultrafilters.LambdaOrder

/-!
# Binary strings in a deciding chain

Failure of the prefix test at comparable lengths has a primitive recursive
witness. Transferring that witness gives a characterization by *all* bit
positions in the model, without bounding the lengths by standard numerals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}


variable (C : Frame indexed)

def len (p : C.Num) := C.unary Word.length_pr p
def bit (p i : C.Num) := C.binary Word.bit_pr p i
def flip (k p : C.Num) := C.binary Word.flip_pr k p
def extend (p k : C.Num) := C.binary Word.extend_pr p k
def Prefix (p q : C.Num) := C.binary Word.extendsB_pr p q = C.zero

theorem bit_le (p i : C.Num) : C.LE (C.bit p i) (C.succ C.zero) := by
  cases indexed with
  | false => exact (C.localRules rfl).bitBound p i C.zero C.zero
  | true =>
    have a := Computes.var C (args2 p i) 0
    have b := Computes.var C (args2 p i) 1
    exact ((a.binary b Word.bit_pr).le (Computes.zero C _).succ).valid fun _ =>
      Word.bit_le _ _

theorem prefix_iff (p q : C.Num) :
    C.Prefix p q ↔ C.LE (C.len p) (C.len q) ∧
      ∀ i, C.LT i (C.len p) → C.bit p i = C.bit q i := by
  cases indexed with
  | false =>
    have b := C.localRules rfl
    constructor
    · intro h
      exact ⟨b.prefixLen p q C.zero C.zero h, fun i => b.prefixBit p q i C.zero h⟩
    · rintro ⟨h,t⟩
      by_contra bad
      obtain ⟨hi,ne⟩ := b.prefixWitness p q C.zero C.zero h bad
      exact ne (t _ hi)
  | true =>
    have a := Computes.var C (args2 p q) 0
    have b := Computes.var C (args2 p q) 1
    have test := (a.binary b Word.extendsB_pr).eq (Computes.zero C _)
    have le := (a.unary Word.length_pr).le (b.unary Word.length_pr)
    constructor
    · intro h
      refine ⟨(test.imp le).valid (fun _ e => ((Word.extendsB_iff _ _).mp e).1) h, ?_⟩
      intro i
      have u := Computes.var C (args3 p q i) 0
      have v := Computes.var C (args3 p q i) 1
      have j := Computes.var C (args3 p q i) 2
      have ok := (u.binary v Word.extendsB_pr).eq (Computes.zero C _)
      have eq := (u.binary j Word.bit_pr).eq (v.binary j Word.bit_pr)
      exact (ok.imp ((j.lt (u.unary Word.length_pr)).imp eq)).valid
        (fun _ e => ((Word.extendsB_iff _ _).mp e).2 _) h
    · rintro ⟨h, bits⟩
      by_contra bad
      have w := a.binary b Word.diff_pr
      have lt := w.lt (a.unary Word.length_pr)
      have eq := (a.binary w Word.bit_pr).eq (b.binary w Word.bit_pr)
      obtain ⟨hi, ne⟩ := (le.imp (test.neg.imp (lt.and eq.neg))).valid
        (fun _ => Word.diff_spec _ _) h bad
      exact ne (bits _ hi)

theorem prefix_refl (p : C.Num) : C.Prefix p p :=
  (C.prefix_iff p p).mpr ⟨.refl _, fun _ _ => rfl⟩

theorem Prefix.trans {C : Frame indexed} {p q r : C.Num}
    (h : C.Prefix p q) (g : C.Prefix q r) : C.Prefix p r := by
  obtain ⟨a, ha⟩ := (C.prefix_iff _ _).mp h
  obtain ⟨b, hb⟩ := (C.prefix_iff _ _).mp g
  exact (C.prefix_iff _ _).mpr ⟨a.trans b, fun i hi =>
    (ha i hi).trans (hb i (hi.of_le a))⟩

theorem flip_twice (k p : C.Num) : C.flip k (C.flip k p) = p := by
  cases indexed with
  | false => exact (C.localRules rfl).flipTwice k p C.zero C.zero
  | true =>
    have a := Computes.var C (args2 k p) 0
    have b := Computes.var C (args2 k p) 1
    exact ((a.binary (a.binary b Word.flip_pr) Word.flip_pr).eq b).valid fun _ =>
      Word.flip_twice _ _

theorem flip_length (k p : C.Num) : C.len (C.flip k p) = C.len p := by
  cases indexed with
  | false => exact (C.localRules rfl).flipLen k p C.zero C.zero
  | true =>
    have a := Computes.var C (args2 k p) 0
    have b := Computes.var C (args2 k p) 1
    exact (((a.binary b Word.flip_pr).unary Word.length_pr).eq
      (b.unary Word.length_pr)).valid fun _ => Word.flip_length _ _

open scoped Classical in
theorem flip_bit (k p i : C.Num) (hi : C.LT i (C.len p)) :
    C.bit (C.flip k p) i = if C.LT i k then C.bit p i
      else C.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) (C.bit p i) := by
  cases indexed with
  | false =>
    split
    · exact (C.localRules rfl).flipBefore k p i C.zero hi ‹_›
    · exact (C.localRules rfl).flipAfter k p i C.zero hi ‹_›
  | true =>
    have a := Computes.var C (args3 k p i) 0
    have b := Computes.var C (args3 k p i) 1
    have j := Computes.var C (args3 k p i) 2
    have front := j.lt (b.unary Word.length_pr)
    have x := (a.binary b Word.flip_pr).binary j Word.bit_pr
    have y := b.binary j Word.bit_pr
    split
    · next h =>
        exact (front.imp ((j.lt a).imp (x.eq y))).valid
          (fun _ l b => (Word.flip_bit _ _ _ l).trans (ite_eq_left b)) hi h
    · next h =>
        have v := y.unary (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
        exact (front.imp ((j.lt a).neg.imp (x.eq v))).valid
          (fun _ l b => (Word.flip_bit _ _ _ l).trans (ite_eq_right b)) hi h

theorem Prefix.flip {C : Frame indexed} {p q : C.Num} (h : C.Prefix p q) (k : C.Num) :
    C.Prefix (C.flip k p) (C.flip k q) := by
  obtain ⟨le, e⟩ := (C.prefix_iff _ _).mp h
  rw [prefix_iff, flip_length, flip_length]
  refine ⟨le, fun i hi => ?_⟩
  rw [flip_bit _ _ _ _ hi, flip_bit _ _ _ _ (hi.of_le le), e i hi]

theorem extend_spec (p k : C.Num) :
    C.Prefix p (C.extend p k) ∧ C.LT k (C.len (C.extend p k)) := by
  cases indexed with
  | false => exact (C.localRules rfl).extend p k C.zero C.zero
  | true =>
    have a := Computes.var C (args2 p k) 0
    have b := Computes.var C (args2 p k) 1
    have s := a.binary b Word.extend_pr
    have t := (a.binary s Word.extendsB_pr).eq (Computes.zero C _)
    exact (t.and (b.lt (s.unary Word.length_pr))).valid fun _ => Word.extend_spec _ _


namespace Poly

variable {C : Frame indexed} {Γ : Ctx} {x y : Args C Γ → C.Num}

theorem len (a : Poly C Γ x) : Poly C Γ (fun e => C.len (x e)) :=
  a.unary Word.length_pr

theorem bit (a : Poly C Γ x) (b : Poly C Γ y) : Poly C Γ (fun e => C.bit (x e) (y e)) :=
  a.binary Word.bit_pr b

theorem flip (a : Poly C Γ x) (b : Poly C Γ y) : Poly C Γ (fun e => C.flip (x e) (y e)) :=
  a.binary Word.flip_pr b

theorem extend (a : Poly C Γ x) (b : Poly C Γ y) : Poly C Γ (fun e => C.extend (x e) (y e)) :=
  a.binary Word.extend_pr b

theorem extendsB (a : Poly C Γ x) (b : Poly C Γ y) :
    Poly C Γ (fun e => C.binary Word.extendsB_pr (x e) (y e)) :=
  a.binary Word.extendsB_pr b

theorem «prefix» (a : Poly C Γ x) (b : Poly C Γ y) :
    Numeric C Γ (fun e => C.Prefix (x e) (y e)) :=
  Numeric.zero (a.extendsB b)

end Poly

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
