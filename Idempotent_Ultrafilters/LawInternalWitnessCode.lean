module

public import Idempotent_Ultrafilters.LawBorelBody
public import Idempotent_Ultrafilters.RelTagDecode

/-!
# Positive sample codes and simultaneous local checks

A projection of a coded countable intersection of open sets is enough:
neither a code for its complement nor a rank for that code is needed.
All codes are interpreted on ambient reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open ForcingName Set Words Track Rel.Profile.Tag

def Projects (r : Set ℕ) (K : Set Law.Sample) :=
  ∀ z, z ∈ K ↔ ∃ w : Set ℕ, GCode r (SeedCode.zip (raw z) w)

def PositiveCode (W : Set V) (K : Set Law.Sample) :=
  ∃ r ∈ reals W, Projects r K

namespace Joint

def left (u : Set ℕ) := {i | i+i ∈ u}
def right (u : Set ℕ) := {i | i+i+1 ∈ u}

@[simp] theorem left_zip (a b : Set ℕ) : left (SeedCode.zip a b) = a :=
  Set.ext (SeedCode.zip_even _ _)

@[simp] theorem right_zip (a b : Set ℕ) : right (SeedCode.zip a b) = b :=
  Set.ext (SeedCode.zip_odd _ _)

theorem unzip (u : Set ℕ) : SeedCode.zip (left u) (right u) = u := by
  ext i
  rcases Nat.even_or_odd i with ⟨n,e⟩|⟨n,e⟩
  · rw [e,SeedCode.zip_even]; rfl
  · rw [show i = n+n+1 by omega,SeedCode.zip_odd]; rfl

variable {W : Set V} {k : ℕ} {u : Env k → Set ℕ} {n j i m : Env k → ℕ}
  {r A X : Set ℕ} {f : ℕ → ℕ}

theorem left_term (h : TransitiveZF W) (mu : RealTerm W u) :
    RealTerm W fun v => left (u v) := by
  apply realAbstraction h (fun v i => i+i ∈ u v)
  have a := (first W k).num h
  exact FilterTest.digit (plus h a a) mu.weaken

theorem right_term (h : TransitiveZF W) (mu : RealTerm W u) :
    RealTerm W fun v => right (u v) := by
  apply realAbstraction h (fun v i => i+i+1 ∈ u v)
  have a := (first W k).num h
  exact FilterTest.digit ((plus h a a).succ h) mu.weaken

def Accept (r : Set ℕ) (n j : ℕ) (a : Set ℕ) :=
  ∃ c, Bases.cell n c ∈ r ∧ size c ≤ j ∧ ∀ i < size c, (i ∈ a ↔ entry c i = 1)

def Flip (A : Set ℕ) (n : ℕ) (x y : Set ℕ) :=
  n+1 ∈ A ↔ (n+n ∈ x ∧ n+n ∉ y) ∨ (n+n ∈ y ∧ n+n ∉ x)

def Same (p i : ℕ) (x : Set ℕ) :=
  p+p+1 ∈ x ↔ i+i+1 ∈ x

def Meet (f : ℕ → ℕ) (X : Set ℕ) (n j : ℕ) (x y : Set ℕ) :=
  ∃ m ∈ X, n < m ∧ ∀ i ≤ n, let p := f (Bases.cell i m)
    p ≤ j ∧ Same p i x ∧ Same p i y

def Check (r A X : Set ℕ) (f : ℕ → ℕ) (n j : ℕ) (u : Set ℕ) :=
  n ≤ j ∧ Accept r n j (left u) ∧ Accept r n j (right u) ∧
    Flip A n (left (left u)) (left (right u)) ∧
      Meet f X n j (left (left u)) (left (right u))

theorem accept_def (h : TransitiveZF W) (mr : r ∈ reals W)
    (mn : Number W n) (mj : Number W j) (mu : RealTerm W u) :
    Definable W fun v => Accept r (n v) (j v) (u v) := by
  apply exNat h
  have c := (first W k).num h
  apply (FilterTest.digit (numbered h mn.lift c) (A := fun _ => r) (Term.param mr)).and
  apply (Diagonal.le (size_def h c) mj.lift).and
  apply allNat h
  have a := (first W (k+1)).num h
  apply ((a.mem (size_def h c.lift)).congr fun _ _ => nat_mem).imp
  exact (FilterTest.digit a mu.weaken.weaken).iff
    (((entry_def h c.lift a).eq (Term.param (nat_mem_model h 1))).congr fun _ _ => nat_inj.eq_iff)

variable {x y : Env k → Set ℕ}

theorem flip_def (h : TransitiveZF W) (ma : A ∈ reals W)
    (mn : Number W n) (mx : RealTerm W x) (my : RealTerm W y) :
    Definable W fun v => Flip A (n v) (x v) (y v) := by
  have a := FilterTest.digit (plus h mn mn) mx
  have b := FilterTest.digit (plus h mn mn) my
  exact (FilterTest.digit (mn.succ h) (A := fun _ => A) (Term.param ma)).iff
    ((a.and b.neg).or (b.and a.neg))

theorem same_def (h : TransitiveZF W)
    (mp : Number W j) (mi : Number W i) (mx : RealTerm W x) :
    Definable W fun v => Same (j v) (i v) (x v) :=
  (FilterTest.digit ((plus h mp mp).succ h) mx).iff (FilterTest.digit ((plus h mi mi).succ h) mx)

theorem meet_def (h : TransitiveZF W) (mf : MapCode W f) (ms : X ∈ reals W)
    (mn : Number W n) (mj : Number W j) (mx : RealTerm W x) (my : RealTerm W y) :
    Definable W fun v => Meet f X (n v) (j v) (x v) (y v) := by
  apply exNat h
  have b := (first W k).num h
  apply (FilterTest.digit b (A := fun _ => X) (Term.param ms)).and
  apply ((mn.lift.mem b).congr fun _ _ => nat_mem).and
  apply allNat h
  have a := (first W (k+1)).num h
  have p := apply_number h (f := f) mf (numbered h a b.lift)
  exact (Diagonal.le a mn.lift.lift).imp ((Diagonal.le p mj.lift.lift).and
    ((same_def h p a mx.weaken.weaken).and (same_def h p a my.weaken.weaken)))

theorem check_def (h : TransitiveZF W) (mr : r ∈ reals W) (ma : A ∈ reals W)
    (ms : X ∈ reals W) (mf : MapCode W f)
    (mn : Number W n) (mj : Number W j) (mu : RealTerm W u) :
    Definable W fun v => Check r A X f (n v) (j v) (u v) := by
  have a := left_term h mu
  have b := right_term h mu
  have c := left_term h a
  have d := left_term h b
  exact (Diagonal.le mn mj).and ((accept_def h mr mn mj a).and ((accept_def h mr mn mj b).and
    ((flip_def h ma mn c d).and (meet_def h mf ms mn mj c d))))

end Joint

end Idempotent_Ultrafilters.Universe.Sample
