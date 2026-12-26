module

public import Idempotent_Ultrafilters.LevelRealName
public import Idempotent_Ultrafilters.CodeGood

/-!
# Recognizing reals from a coded membership diagram

The predicate for a digit uses a table on numbers and names. A table
is a single set of codes of pairs; in particular, all quantifiers used
to recognize a real range over numbers and sets of numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

def CodeSuccessor (r : Set ℕ) (E R : Set (Name ℕ × Name ℕ)) (t u : Name ℕ) :=
  ∀ v, Good r v → ((v,t) ∈ R ↔ (v,u) ∈ E ∨ (v,u) ∈ R)

def CodeNatTable (r : Set ℕ) (E R : Set (Name ℕ × Name ℕ)) (P : Set (ℕ × Name ℕ)) :=
  (∀ t, (0,t) ∈ P ↔ Good r t ∧ ∀ u, Good r u → (u,t) ∉ R) ∧
  (∀ n t, (n+1,t) ∈ P ↔ Good r t ∧ ∃ u, (n,u) ∈ P ∧ CodeSuccessor r E R t u)

def RepresentsNat (r : Set ℕ) (E R : Set (Name ℕ × Name ℕ)) (n : ℕ) (t : Name ℕ) :=
  ∃ P, CodeNatTable r E R P ∧ (n,t) ∈ P

def Represents (r : Set ℕ) (E R : Set (Name ℕ × Name ℕ)) (X : Set ℕ) (t : Name ℕ) : Prop :=
  Good r t ∧ (∀ u, Good r u → ((u,t) ∈ R ↔ ∃ n ∈ X, RepresentsNat r E R n u)) ∧
    ∀ n ∈ X, ∃ u, Good r u ∧ RepresentsNat r E R n u

theorem representsNat_iff {r : Set ℕ} (h : NatOrder r) (E R : Set (Name ℕ × Name ℕ))
    (n : ℕ) (t : Name ℕ) :
    RepresentsNat r E R n t ↔
      @NatName ℕ h.order (fun x y => (x,y) ∈ E) (fun x y => (x,y) ∈ R) n t := by
  constructor
  · rintro ⟨P,hp,ht⟩
    exact ⟨fun i u => (i,u) ∈ P,hp,ht⟩
  · rintro ⟨P,hp,ht⟩
    exact ⟨{p | P p.1 p.2},hp,ht⟩

theorem represents_iff {r : Set ℕ} (h : NatOrder r) (E R : Set (Name ℕ × Name ℕ))
    (X : Set ℕ) (t : Name ℕ) :
    Represents r E R X t ↔
      @RealName ℕ h.order (fun x y => (x,y) ∈ E) (fun x y => (x,y) ∈ R) X t := by
  unfold Represents
  simp only [representsNat_iff h]
  rfl

variable {A : Type} {c : Ctx A} {r X : A → Set ℕ} {E R : A → Set (Name ℕ × Name ℕ)}
    {t u : A → Name ℕ} {n : A → ℕ} {P : A → Set (ℕ × Name ℕ)}

theorem D.codeSuccessor (hr : S c r) (he : S c E) (hm : S c R) (ht : T c t) (hu : T c u) :
    D c fun a => CodeSuccessor (r a) (E a) (R a) (t a) (u a) := by
  unfold CodeSuccessor
  apply D.all
  have v := T.var (c := c) (α := Name ℕ)
  exact (D.good hr.num v).imp (((v.pair ht.num).mem hm.num).iff
    (((v.pair hu.num).mem he.num).disj ((v.pair hu.num).mem hm.num)))

theorem D.codeNatTable (hr : S c r) (he : S c E) (hm : S c R) (hp : S c P) :
    D c fun a => CodeNatTable (r a) (E a) (R a) (P a) := by
  unfold CodeNatTable
  apply D.conj
  · apply D.all
    have t := T.var (c := c) (α := Name ℕ)
    apply (((T.const 0).pair t).mem hp.num).iff
    apply (D.good hr.num t).conj
    apply D.all
    exact (D.good hr.num.num T.var).imp ((T.var.pair t.num).mem hm.num.num).neg
  · apply D.all
    apply D.all
    have i := T.var (c := c) (α := ℕ)
    have t := T.var (c := c.num ℕ) (α := Name ℕ)
    apply (((i.num.add (T.const 1)).pair t).mem hp.num.num).iff
    apply (D.good hr.num.num t).conj
    apply D.ex
    exact ((i.num.num.pair T.var).mem hp.num.num.num).conj
      (D.codeSuccessor hr.num.num.num he.num.num.num hm.num.num.num t.num T.var)

theorem D.representsNat (hr : S c r) (he : S c E) (hm : S c R) (hn : T c n) (ht : T c t) :
    D c fun a => RepresentsNat (r a) (E a) (R a) (n a) (t a) := by
  unfold RepresentsNat
  apply D.exSet
  exact (D.codeNatTable hr.set he.set hm.set S.var).conj ((hn.set.pair ht.set).mem S.var)

theorem D.represents (hr : S c r) (he : S c E) (hm : S c R) (hx : S c X) (ht : T c t) :
    D c fun a => Represents (r a) (E a) (R a) (X a) (t a) := by
  unfold Represents
  apply (D.good hr ht).conj
  apply D.conj
  · apply D.all
    have u := T.var (c := c) (α := Name ℕ)
    apply (D.good hr.num u).imp
    apply ((u.pair ht.num).mem hm.num).iff
    apply D.ex
    exact (T.var.mem hx.num.num).conj
      (D.representsNat hr.num.num he.num.num hm.num.num T.var u.num)
  · apply D.all
    have i := T.var (c := c) (α := ℕ)
    apply (i.mem hx.num).imp
    apply D.ex
    exact (D.good hr.num.num T.var).conj
      (D.representsNat hr.num.num he.num.num hm.num.num i.num T.var)

end Idempotent_Ultrafilters.Constructible
