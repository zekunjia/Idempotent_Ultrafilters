module

public import Idempotent_Ultrafilters.RawReduction
public import Idempotent_Ultrafilters.TwoInputs
public import Idempotent_Ultrafilters.RawPath

/-!
# Pairs of prefixes for an internal selection table

A frame records a common selected center and the two finite prefixes
strictly below it. The next right prefix introduces no new points above
the old center until the new left prefix has run out. This condition uses
only comparisons of numbers, without computing any cardinalities.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Two

open ForcingName Set Words

variable {M : Set V} {Z : Set ℕ} {t : Table}

structure Frame where
  b : ℕ
  left : Set ℕ
  right : Set ℕ

def Frame.part (P : Frame) (i : Bool) := if i then P.right else P.left

def Good (Z : Set ℕ) (F : Mixed.Family) (P : Frame) : Prop :=
  P.b ∈ Z ∧
  (∀ i, P.part i ⊆ Z ∧ P.part i ⊆ Iio P.b ∧ P.part i ∈ F) ∧
  ∃ m < P.b, P.right ⊆ Iio m

def Next (P Q : Frame) : Prop :=
  P.b < Q.b ∧
  (∀ i, P.b ∈ Q.part i ∧ ∀ j, j < P.b → (j ∈ Q.part i ↔ j ∈ P.part i)) ∧
  ∀ a ∈ Q.left, ∀ j ∈ Q.right, j < a → j ≤ P.b

def Active (M : Set V) (t : Table) := {s ∈ reals M | t s}

def Works (M : Set V) (t : Table) (Z : Set ℕ) : Prop :=
  ∀ D ∈ reals M, D ⊆ Z → D.Infinite → (selected t D).Infinite

theorem finite_real (h : TransitiveZF M) {s : Set ℕ} (hf : s.Finite) : s ∈ reals M := by
  induction s, hf using Set.Finite.induction_on with
  | empty => exact empty_real h
  | @insert i s _ _ ih =>
    have he : ({i} : Set ℕ) = {j | i ≤ j} \ {j | i+1 ≤ j} := by ext j; simp; omega
    rw [← singleton_union,he]
    exact union_real h (diff_real h (tail_mem_reals h i) (tail_mem_reals h _)) ih

private theorem next_prefix (h : TransitiveZF M) (hz : Z ∈ reals M) (hi : Z.Infinite)
    (hs : Works M t Z) {s : Set ℕ} (hsub : s ⊆ Z) {b : ℕ} (hb : s ⊆ Iic b) :
    ∃ S ∈ Active M t, S ⊆ Z ∧ S.Finite ∧ s ⊆ S ∧ ∀ i ∈ S, i ≤ b → i ∈ s := by
  let D := s ∪ (Z \ Iic b)
  have hd : D ⊆ Z := union_subset hsub sdiff_subset
  have hr : D ∈ reals M := union_real h (finite_real h ((finite_Iic _).subset hb))
    (diff_real h hz (finite_real h (finite_Iic b)))
  have inf : D.Infinite := (hi.sdiff (finite_Iic b)).mono subset_union_right
  obtain ⟨a,⟨_,ha⟩,hab⟩ := (hs D hr hd inf).exists_gt b
  have hf : (D ∩ Iio a).Finite := (finite_Iio a).subset inter_subset_right
  refine ⟨_,⟨finite_real h hf,ha⟩,inter_subset_left.trans hd,hf,?_,?_⟩
  · exact fun _ hx => ⟨Or.inl hx,lt_of_le_of_lt (hb hx) hab⟩
  · exact fun _ hx he => hx.1.resolve_right fun hh => hh.2 he

private theorem surround (hi : Z.Infinite) {F : Mixed.Family} {L R : Set ℕ}
    (hl : L ∈ F) (hr : R ∈ F) (hL : L ⊆ Z) (hR : R ⊆ Z)
    (fl : L.Finite) (fr : R.Finite) : ∃ b, Good Z F ⟨b,L,R⟩ := by
  obtain ⟨m,hm⟩ := (fl.union fr).bddAbove
  obtain ⟨b,hb,hb'⟩ := hi.exists_gt (m+1)
  have lt : L ∪ R ⊆ Iio (m+1) := fun _ he => Nat.lt_succ_of_le (hm he)
  have lb : Iio (m+1) ⊆ Iio b := Iio_subset_Iio hb'.le
  refine ⟨b,hb,?_,m+1,hb',subset_union_right.trans lt⟩
  rintro (_|_)
  · exact ⟨hL,subset_union_left.trans (lt.trans lb),hl⟩
  · exact ⟨hR,subset_union_right.trans (lt.trans lb),hr⟩

theorem initial (h : TransitiveZF M) (hz : Z ∈ reals M) (hi : Z.Infinite)
    (hs : Works M t Z) : ∃ P, Good Z (Active M t) P := by
  obtain ⟨S,ht,hS,hf,_⟩ :=
    next_prefix h hz hi hs (empty_subset _) (b := 0) (empty_subset _)
  obtain ⟨b,hb⟩ := surround hi ht ht hS hS hf hf
  exact ⟨_,hb⟩

theorem advance (h : TransitiveZF M) (hz : Z ∈ reals M) (hi : Z.Infinite)
    (hs : Works M t Z) (P : Frame) (hp : Good Z (Active M t) P) :
    ∃ Q, Good Z (Active M t) Q ∧ Next P Q := by
  have hb (i : Bool) : insert P.b (P.part i) ⊆ Iic P.b :=
    insert_subset (mem_Iic.mpr le_rfl) ((hp.2.1 i).2.1.trans Iio_subset_Iic_self)
  have hsub (i : Bool) : insert P.b (P.part i) ⊆ Z :=
    insert_subset hp.1 (hp.2.1 i).1
  obtain ⟨L,htl,hl,hfl,hol,hnl⟩ := next_prefix h hz hi hs (hsub false) (hb false)
  obtain ⟨a,ha⟩ := hfl.bddAbove
  have hlb : P.b ≤ a := ha (hol (mem_insert _ _))
  obtain ⟨R,htr,hr,hfr,hor,hnr⟩ :=
    next_prefix h hz hi hs (hsub true) ((hb true).trans (Iic_subset_Iic.mpr hlb))
  obtain ⟨b,hg⟩ := surround hi htl htr hl hr hfl hfr
  refine ⟨_,hg,(hg.2.1 false).2.1 (hol (mem_insert _ _)),?_,?_⟩
  · rintro (_|_)
    · exact ⟨hol (mem_insert _ _),fun j hj =>
        ⟨fun e => (hnl j e hj.le).resolve_left hj.ne,fun e => hol (Or.inr e)⟩⟩
    · exact ⟨hor (mem_insert _ _),fun j hj =>
        ⟨fun e => (hnr j e (hj.le.trans hlb)).resolve_left hj.ne,fun e => hor (Or.inr e)⟩⟩
  · intro k hk j hj hjk
    exact hb true (hnr j hj (hjk.le.trans (ha hk)))

end Idempotent_Ultrafilters.Universe.Two
