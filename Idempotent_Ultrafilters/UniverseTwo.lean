module

public import Idempotent_Ultrafilters.UniverseTwoPath

/-!
# Two internal inputs with intersecting selections and joint coverage

Every stage center is selected by both limiting inputs. At a point between
successive centers, either the whole next left prefix is below the point,
or the right input has not gained any new points above the old center.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set Words

namespace Two

variable {M : Set V} {Z : Set ℕ} {t : Table} {P : ℕ → Frame}

private theorem count_le {A : Set ℕ} {n : ℕ} (h : A ⊆ Iio n) : A.ncard ≤ n := by
  have e : Iio n = (↑(Finset.range n) : Set ℕ) := by ext; simp
  simpa only [e,ncard_coe_finset,Finset.card_range] using ncard_le_ncard h (finite_Iio n)

theorem prefix_eq (hg : ∀ n, Good Z (Active M t) (P n))
    (ha : ∀ n, Next (P n) (P (n+1))) (i : Bool) (n : ℕ) :
    (⋃ k, (P k).part i) ∩ Iio (P n).b = (P n).part i := by
  have hb : StrictMono (fun k => (P k).b) := strictMono_nat_of_lt_succ fun k => (ha k).1
  have hs : Monotone (fun k => (P k).part i) := monotone_nat_of_le_succ
    fun k _ he => (((ha k).2.1 i).2 _ (((hg k).2.1 i).2.1 he)).mpr he
  have upper (j : ℕ) (hj : j < (P n).b) (k : ℕ) : j ∈ (P k).part i → j ∈ (P n).part i := by
    induction k with
    | zero => exact fun e => hs (Nat.zero_le n) e
    | succ k ih =>
      rcases le_or_gt n k with hle | hgt
      · exact fun e => ih ((((ha k).2.1 i).2 j (hj.trans_le (hb.monotone hle))).mp e)
      · exact fun e => hs hgt e
  ext j
  constructor
  · rintro ⟨he, hj⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp he
    exact upper j hj k hk
  · exact fun e => ⟨mem_iUnion.mpr ⟨n,e⟩,((hg n).2.1 i).2.1 e⟩

theorem interval_index {b : ℕ → ℕ} (h : StrictMono b) (j : ℕ) (hj : b 0 ≤ j) :
    ∃ n, b n ≤ j ∧ j < b (n+1) :=
  Words.interval_index h j hj

theorem cover_between (hg : ∀ n, Good Z (Active M t) (P n))
    (ha : ∀ n, Next (P n) (P (n+1))) {D : Bool → Set ℕ}
    (hp : ∀ i n, D i ∩ Iio (P n).b = (P n).part i)
    (hm : ∀ i n, (P n).b ∈ selected t (D i)) {n j : ℕ}
    (hn : (P n).b ≤ j) (hn' : j < (P (n+1)).b) :
    j ∈ reach (band (D false)) (selected t (D false)) ∪
      reach (band (D true)) (selected t (D true)) := by
  by_cases he : (P (n+1)).left ⊆ Iio j
  · refine Or.inl ⟨_,hm false (n+1),?_⟩
    rw [band,max_eq_left hn'.le,min_eq_right hn'.le,hp]
    exact count_le he
  · obtain ⟨a,ha',ha''⟩ := Set.not_subset.mp he
    have hja : j ≤ a := le_of_not_gt ha''
    refine Or.inr ⟨_,hm true n,?_⟩
    rw [band,max_eq_right hn,min_eq_left hn]
    obtain ⟨m,hmb,hs⟩ := (hg n).2.2
    have sub : D true ∩ Iio j ⊆ insert (P n).b (Iio m) := by
      rintro k ⟨hk,hkj⟩
      have hr : k ∈ (P (n+1)).right := by
        change k ∈ (P (n+1)).part true
        rw [← hp]
        exact ⟨hk,lt_trans hkj hn'⟩
      have hle := (ha n).2.2 a ha' k hr (lt_of_lt_of_le hkj hja)
      rcases hle.eq_or_lt with e|e
      · exact Or.inl e
      · exact Or.inr (hs ((((ha n).2.1 true).2 k e).mp hr))
    have hm' : (Iio m).ncard ≤ m := count_le Subset.rfl
    exact (ncard_le_ncard sub ((finite_Iio _).insert _)).trans
      ((ncard_insert_le _ _).trans ((Nat.succ_le_succ hm').trans hmb))

end Two

theorem two_inputs {M : Set V} (h : TransitiveZF M) (hc : DependentChoice M)
    {Z : Set ℕ} (hz : Z ∈ reals M) (hi : Z.Infinite) {t : Words.Table}
    (ht : family {s ∈ reals M | t s} ∈ M)
    (hs : ∀ D ∈ reals M, D ⊆ Z → D.Infinite → (Words.selected t D).Infinite) :
    ∃ D ∈ reals M, ∃ E ∈ reals M, D ⊆ Z ∧ E ⊆ Z ∧ D.Infinite ∧ E.Infinite ∧
      (Words.selected t D ∩ Words.selected t E).Infinite ∧
      ∃ b, ∀ n : ℕ, b ≤ n → n ∈ Words.reach (Words.band D) (Words.selected t D) ∪
        Words.reach (Words.band E) (Words.selected t E) := by
  obtain ⟨P,hg,ha,hD⟩ := Two.path h hc hz hi ht hs
  let b (n : ℕ) := (P n).b
  let D (i : Bool) := ⋃ n, (P n).part i
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun n => (ha n).1
  have hp (i n) : D i ∩ Iio (b n) = (P n).part i := Two.prefix_eq hg ha i n
  have hm (i n) : b n ∈ selected t (D i) := by
    refine ⟨mem_iUnion.mpr ⟨n+1,((ha n).2.1 i).1⟩,?_⟩
    rw [hp]
    exact ((hg n).2.1 i).2.2.2
  have sub (i) : D i ⊆ Z := iUnion_subset fun n => ((hg n).2.1 i).1
  have inf : (range b).Infinite := infinite_range_of_injective hb.injective
  have hiD (i) : (D i).Infinite := inf.mono (range_subset_iff.mpr fun n => (hm i n).1)
  refine ⟨D false,hD _,D true,hD _,sub _,sub _,hiD _,hiD _,?_,b 0,?_⟩
  · exact inf.mono (range_subset_iff.mpr fun n => ⟨hm false n,hm true n⟩)
  intro j hj
  obtain ⟨n,hn,hn'⟩ := Two.interval_index hb j hj
  exact Two.cover_between hg ha hp hm hn hn'

end Idempotent_Ultrafilters.Universe
