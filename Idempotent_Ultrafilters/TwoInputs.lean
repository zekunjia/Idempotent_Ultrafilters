module

public import Idempotent_Ultrafilters.Contact
public import Mathlib.Data.Set.Card

/-!
# Two inputs for a selection table

Membership of a selected point depends on the strict prefix below it.
We build two increasing inputs whose selected points overlap infinitely
and whose neighborhoods together cover a tail. The neighborhood test
uses the count of elements below a cutoff instead of an enumeration.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set

def band (D : Set ℕ) (a j : ℕ) : Prop :=
  (D ∩ Iio (max a j)).ncard ≤ min a j

theorem band_finite {D : Set ℕ} (h : D.Infinite) : FiniteNeighbors (band D) := by
  have aux (i : ℕ) : {j | band D i j}.Finite := by
    obtain ⟨E, he, hf, hn⟩ := h.exists_subset_ncard_eq (i+1)
    obtain ⟨b, hb⟩ := hf.bddAbove
    apply (finite_Iic b).subset
    intro j hj
    change j ≤ b
    by_contra! lt
    have hs : E ⊆ D ∩ Iio (max i j) :=
      fun _ hx => ⟨he hx, (hb hx).trans_lt (lt.trans_le (le_max_right i j))⟩
    have hc := ncard_le_ncard hs ((finite_Iio _).subset inter_subset_right)
    rw [hn] at hc
    exact Nat.not_succ_le_self i (hc.trans (le_trans hj (min_le_left i j)))
  refine ⟨aux, ?_⟩
  intro j
  apply (aux j).subset
  intro i hi
  change band D j i
  simpa only [band, max_comm i j, min_comm i j] using (show band D i j from hi)

abbrev Table := Set ℕ → Prop

def selected (t : Table) (D : Set ℕ) : Set ℕ :=
  {a | a ∈ D ∧ t (D ∩ Iio a)}

def Selects (t : Table) (Z : Set ℕ) : Prop :=
  ∀ D : Set ℕ, D ⊆ Z → D.Infinite → (selected t D).Infinite

variable {Z : Set ℕ} {t : Table}

private theorem next_good (hz : Z.Infinite) (ht : Selects t Z) (s : Set ℕ)
    (hs : s ⊆ Z) (b : ℕ) (hb : s ⊆ Iic b) :
    ∃ S : Set ℕ, S ⊆ Z ∧ S.Finite ∧ t S ∧ s ⊆ S ∧ ∀ i ∈ S, i ≤ b → i ∈ s := by
  let D := s ∪ (Z \ Iic b)
  have hd : D ⊆ Z := union_subset hs sdiff_subset
  have hi : D.Infinite := (hz.sdiff (finite_Iic b)).mono subset_union_right
  obtain ⟨a, ⟨_, ha⟩, hab⟩ := (ht D hd hi).exists_gt b
  refine ⟨D ∩ Iio a, inter_subset_left.trans hd, (finite_Iio a).subset inter_subset_right,
    ha, fun _ hx => ⟨Or.inl hx, lt_of_le_of_lt (hb hx) hab⟩, ?_⟩
  intro i hi he
  exact hi.1.resolve_right fun h => h.2 he

private structure Stage (Z : Set ℕ) (t : Table) where
  b : ℕ
  s : Bool → Set ℕ
  center : b ∈ Z
  inside : ∀ i, s i ⊆ Z
  before : ∀ i, s i ⊆ Iio b
  good : ∀ i, t (s i)
  small : (s true).ncard < b

private def Advances (P Q : Stage Z t) : Prop :=
  P.b < Q.b ∧ (∀ i, P.b ∈ Q.s i) ∧
  (∀ i, P.s i ⊆ Q.s i) ∧
  (∀ i, ∀ j ∈ Q.s i, j < P.b → j ∈ P.s i) ∧
  (∀ j ∈ Q.s true, j < (Q.s false).ncard → j ∈ insert P.b (P.s true)) ∧
  ∃ j ∈ Q.s true, j ∉ Q.s false

private theorem make_stage (hz : Z.Infinite) (s : Bool → Set ℕ)
    (hs : ∀ i, s i ⊆ Z) (hf : ∀ i, (s i).Finite) (hg : ∀ i, t (s i)) :
    ∃ P : Stage Z t, P.s = s := by
  obtain ⟨n, hn⟩ := ((hf false).union (hf true)).bddAbove
  obtain ⟨b, hb, hgt⟩ := hz.exists_gt (max n (s true).ncard)
  have hl : ∀ i, s i ⊆ Iio b := by
    intro i j hj
    have he : j ∈ s false ∪ s true := by
      cases i
      · exact Or.inl hj
      · exact Or.inr hj
    exact lt_of_le_of_lt ((hn he).trans (le_max_left _ _)) hgt
  exact ⟨⟨b, s, hb, hs, hl, hg, lt_of_le_of_lt (le_max_right _ _) hgt⟩, rfl⟩

private theorem first_stage (hz : Z.Infinite) (ht : Selects t Z) : Nonempty (Stage Z t) := by
  obtain ⟨S, hs, hf, hg, _⟩ := next_good hz ht ∅ (empty_subset _) 0 (empty_subset _)
  obtain ⟨P, _⟩ := make_stage hz (fun _ => S) (fun _ => hs) (fun _ => hf) (fun _ => hg)
  exact ⟨P⟩

private theorem advance (hz : Z.Infinite) (ht : Selects t Z) (P : Stage Z t) :
    ∃ Q : Stage Z t, Advances P Q := by
  obtain ⟨L, hl, hlf, hlg, hlo, hln⟩ :=
    next_good hz ht (insert P.b (P.s false)) (insert_subset P.center (P.inside _))
      P.b (insert_subset (mem_Iic.mpr le_rfl) ((P.before _).trans Iio_subset_Iic_self))
  obtain ⟨a, ha⟩ := hlf.bddAbove
  obtain ⟨m, hm, hm'⟩ := hz.exists_gt (max a (max P.b L.ncard))
  have hbm : P.b < m := by omega
  have hnm : L.ncard < m := by omega
  have hp : insert m (insert P.b (P.s true)) ⊆ Iic m :=
    insert_subset (mem_Iic.mpr le_rfl) (insert_subset (mem_Iic.mpr hbm.le) fun _ e =>
      mem_Iic.mpr (le_trans (le_of_lt (P.before true e)) hbm.le))
  obtain ⟨R, hr, hrf, hrg, hro, hrn⟩ :=
    next_good hz ht (insert m (insert P.b (P.s true)))
      (insert_subset hm (insert_subset P.center (P.inside _))) m hp
  let s : Bool → Set ℕ := fun i => if i then R else L
  obtain ⟨Q, hq⟩ := make_stage hz s
    (by intro i; cases i; exact hl; exact hr)
    (by intro i; cases i; exact hlf; exact hrf)
    (by intro i; cases i; exact hlg; exact hrg)
  have hnext : P.b < Q.b :=
    Q.before false (by rw [hq]; exact hlo (mem_insert _ _))
  refine ⟨Q, ?_⟩
  unfold Advances
  rw [hq]
  refine ⟨hnext, ?_, ?_, ?_, ?_, m, hro (mem_insert _ _), ?_⟩
  · rintro (_ | _)
    · exact hlo (mem_insert _ _)
    · exact hro (Or.inr (mem_insert _ _))
  · rintro (_ | _) _ e
    · exact hlo (Or.inr e)
    · exact hro (Or.inr (Or.inr e))
  · rintro (_ | _) j hj he
    · exact (hln j hj he.le).resolve_left he.ne
    · have hlt := he.trans hbm
      exact ((hrn j hj hlt.le).resolve_left hlt.ne).resolve_left he.ne
  · intro j hj he
    have hlt := lt_trans (show j < L.ncard from he) hnm
    exact (hrn j hj hlt.le).resolve_left hlt.ne
  · intro he
    have := ha he
    omega

private theorem prefix_eq {P : ℕ → Stage Z t}
    (h : ∀ n, Advances (P n) (P (n+1))) (i : Bool) (n : ℕ) :
    (⋃ k, (P k).s i) ∩ Iio (P n).b = (P n).s i := by
  have hb : StrictMono (fun k => (P k).b) := strictMono_nat_of_lt_succ fun k => (h k).1
  have hs : Monotone (fun k => (P k).s i) := monotone_nat_of_le_succ
    fun k => (h k).2.2.1 i
  have upper (j : ℕ) (hj : j < (P n).b) (k : ℕ) : j ∈ (P k).s i → j ∈ (P n).s i := by
    induction k with
    | zero => exact fun e => hs (Nat.zero_le n) e
    | succ k ih =>
      rcases le_or_gt n k with hle | hgt
      · exact fun e => ih ((h k).2.2.2.1 i j e (hj.trans_le (hb.monotone hle)))
      · exact fun e => hs hgt e
  ext j
  constructor
  · rintro ⟨he, hj⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp he
    exact upper j hj k hk
  · exact fun e => ⟨mem_iUnion.mpr ⟨n, e⟩, (P n).before i e⟩

theorem interval_index {b : ℕ → ℕ} (h : StrictMono b) (j : ℕ) (hj : b 0 ≤ j) :
    ∃ n, b n ≤ j ∧ j < b (n+1) := by
  have he : ∃ n, j < b (n+1) := ⟨j, (h.id_le j).trans_lt (h (Nat.lt_succ_self j))⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases e : Nat.find he with
  | zero => exact hj
  | succ n => exact le_of_not_gt (Nat.find_min he (show n < Nat.find he by omega))

/-- Two distinct inputs have infinitely many selected points in common.
Their two locally finite neighborhoods together cover an entire tail. -/
theorem Selects.two_inputs (ht : Selects t Z) (hz : Z.Infinite) :
    ∃ D E : Set ℕ, D ⊆ Z ∧ E ⊆ Z ∧ D.Infinite ∧ E.Infinite ∧ D ≠ E ∧
      (selected t D ∩ selected t E).Infinite ∧
      ∃ b : ℕ, Ici b ⊆ reach (band D) (selected t D) ∪ reach (band E) (selected t E) := by
  choose step hstep using advance hz ht
  obtain ⟨P₀⟩ := first_stage hz ht
  let P := Nat.rec (motive := fun _ => Stage Z t) P₀ fun _ s => step s
  let b (n : ℕ) := (P n).b
  let D (i : Bool) := ⋃ n, (P n).s i
  have ha (n : ℕ) : Advances (P n) (P (n+1)) := hstep _
  have hb : StrictMono b := strictMono_nat_of_lt_succ fun n => (ha n).1
  have hp (i n) : D i ∩ Iio (b n) = (P n).s i := prefix_eq ha i n
  have hm (i n) : b n ∈ selected t (D i) := by
    refine ⟨mem_iUnion.mpr ⟨n+1, (ha n).2.1 i⟩, ?_⟩
    rw [hp]
    exact (P n).good i
  have hsub (i) : D i ⊆ Z := iUnion_subset fun n => (P n).inside i
  have hi : (range b).Infinite := infinite_range_of_injective hb.injective
  have hinf (i) : (D i).Infinite := hi.mono (range_subset_iff.mpr fun n => (hm i n).1)
  refine ⟨D false, D true, hsub _, hsub _, hinf _, hinf _, ?_, ?_, b 0, ?_⟩
  · intro he
    obtain ⟨j, hj, hn⟩ := (ha 0).2.2.2.2.2
    rw [← hp true (0+1), ← he, hp false (0+1)] at hj
    exact hn hj
  · exact hi.mono (range_subset_iff.mpr fun n => ⟨hm false n, hm true n⟩)
  intro j hj
  obtain ⟨n, hn, hn'⟩ := interval_index hb j hj
  by_cases he : ((P (n+1)).s false).ncard ≤ j
  · refine Or.inl ⟨b (n+1), hm false (n+1), ?_⟩
    rw [band, max_eq_left hn'.le, min_eq_right hn'.le, hp false (n+1)]
    exact he
  · refine Or.inr ⟨b n, hm true n, ?_⟩
    rw [band, max_eq_right hn, min_eq_left hn]
    have hs : D true ∩ Iio j ⊆ insert (b n) ((P n).s true) := by
      rintro a ⟨hd, hl⟩
      have hm' : a ∈ (P (n+1)).s true := by
        rw [← hp true (n+1)]
        exact ⟨hd, lt_trans hl hn'⟩
      exact (ha n).2.2.2.2.1 a hm' (lt_trans hl (lt_of_not_ge he))
    have hf : ((P n).s true).Finite := (finite_Iio _).subset ((P n).before true)
    exact (ncard_le_ncard hs (hf.insert _)).trans
      ((ncard_insert_le _ _).trans (P n).small)

end Idempotent_Ultrafilters.Words
