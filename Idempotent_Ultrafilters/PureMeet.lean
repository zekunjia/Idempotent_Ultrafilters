module

public import Idempotent_Ultrafilters.PureDense
public import Idempotent_Ultrafilters.PureSelectors
public import Idempotent_Ultrafilters.CompareReady

/-! # Uniform dense-set tests on every almost subset -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Pure

open Set

variable {w F : Mixed.Family} {D : V} {s A : Set ℕ}

theorem choose_barrier (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) (hd : D ∈ M)
    (he : ForcingName.Dense {p : Cond M w | Mathias.code p.val ∈ D}) :
    ∃ A ∈ w, ∀ i ∈ A, ∀ s ⊆ Iic i, ∃ B ∈ w,
      Galvin.Accept M (front w D) s B ∧ ∀ j ∈ A, i < j → j ∈ B := by
  have hn : PicksNumbers M w := fun _ p e => select_numbers h hc hw hs p e
  have ht : PicksStems M w := fun _ p e => select_stems h hc hw hs p e
  exact ht (Galvin.Accept M (front w D))
    (fun x y => Galvin.accept_def h (front_mem h hw hd hs.1) x y)
    (fun _ fs => dense_capture h hw hd hs.1 hn ht he fs)

theorem choose_tails (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) (hd : D ∈ M) :
    ∃ A ∈ w, ∀ i ∈ A, ∀ s ⊆ Iic i, s ∈ front w D →
      ∃ B ∈ w, (Mathias.Valid s B ∧ ZFSet.pair (real s) (real B) ∈ D) ∧
        ∀ j ∈ A, i < j → j ∈ B := by
  let P (s B : Set ℕ) :=
    s ∈ front w D → Mathias.Valid s B ∧ ZFSet.pair (real s) (real B) ∈ D
  have test : StemTest M P := by
    intro k a b x y
    exact ((x.mem (Term.param (front_mem h hw hd hs.1))).congr fun _ _ => mem_family).imp
      ((Mathias.valid_def h x y).and ((Term.param hd).relation x y h))
  obtain ⟨A,ha,hit⟩ := select_stems h hc hw hs test (by
    intro s _
    by_cases he : s ∈ front w D
    · obtain ⟨_,B,hb,q⟩ := he
      exact ⟨_,hb,fun _ => q⟩
    · exact ⟨_,hs.1.univ,fun e => (he e).elim⟩)
  refine ⟨_,ha,fun i hi t hl q => ?_⟩
  obtain ⟨B,hb,e,p⟩ := hit i hi t hl
  exact ⟨B,hb,e q,p⟩

theorem initial_cut {X : Set ℕ} (hi : X.Infinite) (hx : (X \ A).Finite) :
    ∃ i ∈ X, i ∈ A ∧ ∀ j ∈ X, i < j → j ∈ A := by
  obtain ⟨k,hk⟩ := finite_high _ hx
  obtain ⟨i,hj,ki⟩ := hi.exists_gt k
  exact ⟨i,hj,of_not_not fun e => ki.not_ge (hk ⟨hj,e⟩),
    fun _ he ij => of_not_not fun e => (ki.trans ij).not_ge (hk ⟨he,e⟩)⟩

theorem sweep (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) (hd : D ∈ M)
    (he : ForcingName.Dense {p : Cond M w | Mathias.code p.val ∈ D}) :
    ∃ A ∈ w, ∀ X : Set ℕ, X.Infinite → (X \ A).Finite →
      ∃ p ∈ through M w X, Mathias.code p.val ∈ D := by
  obtain ⟨A,ha,hit⟩ := choose_barrier h hc hw hs hd he
  obtain ⟨B,hb,fit⟩ := choose_tails h hc hw hs hd
  refine ⟨_,hs.1.inter ha hb,?_⟩
  intro X hi hx
  obtain ⟨i,ix,ia,after⟩ := initial_cut hi hx
  let s := X ∩ Iic i
  have sf : s.Finite := (finite_Iic _).subset inter_subset_right
  obtain ⟨T,ht,acc,last⟩ := hit i ia.1 s inter_subset_right
  have inf : (X ∩ Ioi i).Infinite := by
    apply (hi.sdiff (finite_Iic i)).mono
    exact fun _ hy => ⟨hy.1,Nat.lt_of_not_ge hy.2⟩
  have sub : X ∩ Ioi i ⊆ T := fun j hj => last j (after j hj.1 hj.2).1 hj.2
  obtain ⟨n,hn⟩ := Galvin.Accept.absolute h (hc.dependentChoice h)
    (front_mem h hw hd hs.1) (Two.finite_real h sf) (hs.1.subset ht) acc sub inf
  let t := s ∪ X ∩ Ioi i ∩ Iio n
  have tf : t.Finite := hn.1
  have it : i ∈ t := Or.inl ⟨ix,mem_Iic.mpr le_rfl⟩
  have tx : t ⊆ X :=
    union_subset inter_subset_left (inter_subset_left.trans inter_subset_left)
  let k := tf.toFinset.max' ⟨i,tf.mem_toFinset.mpr it⟩
  have kl : t ⊆ Iic k := fun j hj => Finset.le_max' _ j (tf.mem_toFinset.mpr hj)
  have kx : k ∈ X := tx (tf.mem_toFinset.mp (Finset.max'_mem _ _))
  have ik : i ≤ k := kl it
  have kb : k ∈ B := ik.eq_or_lt.elim (fun e => e ▸ ia.2) (fun e => (after k kx e).2)
  obtain ⟨U,hu,⟨v,d⟩,u⟩ := fit k kb t kl hn
  refine ⟨⟨⟨t,tf,U,hs.1.subset hu,v.2.1,v.2.2⟩,hu⟩,⟨tx,?_⟩,d⟩
  intro j hj
  change j ∈ t ∪ U
  rcases le_or_gt j k with jk|kj
  · left
    rcases le_or_gt j i with ji|ij
    · exact Or.inl ⟨hj,ji⟩
    have kt : k ∈ t := tf.mem_toFinset.mp (Finset.max'_mem _ _)
    exact Or.inr ⟨⟨hj,ij⟩,lt_of_le_of_lt jk
      (kt.resolve_left fun e => ij.not_ge (jk.trans e.2)).2⟩
  · exact Or.inr (u j (after j hj (ik.trans_lt kj)).2 kj)

theorem generic (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) {X : Set ℕ} (hx : Pseudo w X) :
    (site h hw).GroundGeneric (through M w X) := by
  refine ⟨through_filter h hs.1 hx.1,?_⟩
  intro D hd he
  obtain ⟨A,ha,hit⟩ := sweep h hc hw hs hd he
  exact hit X hx.1 (hx.2 A ha)

end Pure

end Idempotent_Ultrafilters.Universe
