module

public import Idempotent_Ultrafilters.PureSeed
public import Idempotent_Ultrafilters.RawOrdinals
public import Idempotent_Ultrafilters.UniverseEncoding

/-!
# Separating ordered parameters into an ordinal tree and one real

The real has a left and a right track at every branching. A coded set
of records witnesses the construction from real and ordinal leaves.
All witnesses and all record components are internal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {k : ℕ}

namespace SeedCode

def zip (A B : Set ℕ) : Set ℕ :=
  {n | ∃ i : ℕ, (n = i + i ∧ i ∈ A) ∨ (n = i + i + 1 ∧ i ∈ B)}

theorem zip_even (A B : Set ℕ) (i : ℕ) : i + i ∈ zip A B ↔ i ∈ A := by
  constructor
  · rintro ⟨j,⟨e,hj⟩|⟨e,_⟩⟩
    · rwa [show i = j by omega]
    · omega
  · exact fun hi => ⟨i,Or.inl ⟨rfl,hi⟩⟩

theorem zip_odd (A B : Set ℕ) (i : ℕ) : i + i + 1 ∈ zip A B ↔ i ∈ B := by
  constructor
  · rintro ⟨j,⟨e,_⟩|⟨e,hj⟩⟩
    · omega
    · rwa [show i = j by omega]
  · exact fun hi => ⟨i,Or.inr ⟨rfl,hi⟩⟩

theorem zip_inj {A B C D : Set ℕ} (e : zip A B = zip C D) : A = C ∧ B = D := by
  constructor
  · ext i
    rw [← zip_even A B,← zip_even C D,e]
  · ext i
    rw [← zip_odd A B,← zip_odd C D,e]

theorem zip_term (h : TransitiveZF M) {a b : Env k → Set ℕ} (ha : RealTerm M a)
    (hb : RealTerm M b) : RealTerm M fun v => zip (a v) (b v) := by
  apply realAbstraction h
  apply exNat h
  have n := ((first M k).num h).lift
  have i := (first M (k+1)).num h
  have d := plus h i i
  exact (((n.eq d).congr fun _ _ => nat_inj.eq_iff).and
    (FilterTest.digit i ha.weaken.weaken)).or
    (((n.eq (Number.succ d h)).congr fun _ _ => nat_inj.eq_iff).and
      (FilterTest.digit i hb.weaken.weaken))

theorem zip_mem (h : TransitiveZF M) {A B : Set ℕ} (ha : A ∈ reals M)
    (hb : B ∈ reals M) : zip A B ∈ reals M := by
  have x : RealTerm M (fun _ : Env 0 => A) := Term.param ha
  have y : RealTerm M (fun _ : Env 0 => B) := Term.param hb
  exact (zip_term h x y).closed Fin.elim0 (fun i => Fin.elim0 i)

noncomputable def record (w t x : V) := ZFSet.pair w (ZFSet.pair t x)

theorem record_mem (h : TransitiveZF M) {w t x : V}
    (hw : w ∈ M) (ht : t ∈ M) (hx : x ∈ M) : record w t x ∈ M :=
  ordered_mem h hw (ordered_mem h ht hx)

theorem record_term (h : TransitiveZF M) {w t x : Env k → V}
    (hw : Term M w) (ht : Term M t) (hx : Term M x) :
    Term M fun v => record (w v) (t v) (x v) :=
  hw.pair (ht.pair hx h) h

def Branch (M : Set V) (K : V → V → V → Prop) (w t x : V) :=
  ∃ p ∈ M, ∃ q ∈ M, ∃ a ∈ M, ∃ b ∈ M, ∃ A ∈ reals M, ∃ B ∈ reals M,
    w = ZFSet.pair (nat 2) (ZFSet.pair p q) ∧ t = real (zip A B) ∧
    x = ZFSet.pair a b ∧ K p (real A) a ∧ K q (real B) b

def Step (M : Set V) (K : V → V → V → Prop) (w t x : V) :=
  (w = ZFSet.pair (nat 0) x ∧ x.IsOrdinal) ∨
  (w = ZFSet.pair (nat 1) (nat 0) ∧ x = t ∧ t ⊆ ZFSet.omega) ∨ Branch M K w t x

def Lists (C w t x : V) := record w t x ∈ C

def Cert (M : Set V) (C : V) :=
  ∀ z ∈ C, ∃ w ∈ M, ∃ t ∈ M, ∃ x ∈ M, record w t x = z ∧ Step M (Lists C) w t x

end SeedCode

def SeedCode (M : Set V) (w t x : V) :=
  ∃ C ∈ M, SeedCode.Lists C w t x ∧ SeedCode.Cert M C

end Idempotent_Ultrafilters.Universe
