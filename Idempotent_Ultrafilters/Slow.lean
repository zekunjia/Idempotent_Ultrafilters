module

public import Idempotent_Ultrafilters.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.Finite

/-!
# Strict reductions through an ordered product

A slow quotient makes every prescribed bound on the quotient index smaller than the
original index on an ultrafilter-large set. This permits a query to read only earlier
bits. Iterated cofinite limits then remove any finite prefix of number quantifiers.
-/

@[expose] public section

open Filter

namespace Idempotent_Ultrafilters

private theorem initial_bound (H : ℕ → ℕ) (i : ℕ) : ∃ k, ∀ j ≤ i, H j < k := by
  induction i with
  | zero =>
    refine ⟨H 0 + 1, ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact Nat.lt_succ_self _
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max k (H (i + 1) + 1), ?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with h | h
    · subst j
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hk j (Nat.le_of_lt_succ h)) (le_max_left _ _)

/-- A sequence lacking a pseudointersection gives a slow map by the first failed test.
Value zero records points that never fail. -/
theorem exists_slow {V : Ultrafilter ℕ} (hf : Free V) (hn : ¬ PPoint V) :
    ∃ h, Slow V h := by
  classical
  have hbad : ∃ A : ℕ → Set ℕ, (∀ i, A i ∈ V) ∧
      ¬ ∃ X ∈ V, ∀ i, ∃ k, ∀ n : ℕ, k ≤ n → n ∈ X → n ∈ A i := by
    by_contra! h
    exact hn ⟨hf, h⟩
  obtain ⟨A, ha, hbad⟩ := hbad
  let h (n : ℕ) := if s : ∃ i, n ∉ A i then Nat.find s + 1 else 0
  refine ⟨h, ?_, ?_⟩
  · intro i hi
    rw [Ultrafilter.mem_map] at hi
    cases i with
    | zero =>
      apply hbad
      refine ⟨_, hi, fun i => ⟨0, ?_⟩⟩
      intro n _ he
      change h n = 0 at he
      by_contra hn
      have s : ∃ i, n ∉ A i := ⟨i, hn⟩
      simp [h, s] at he
    | succ i =>
      apply (Ultrafilter.compl_notMem_iff.mpr (ha i))
      refine Filter.mem_of_superset hi ?_
      intro n he
      change h n = i + 1 at he
      by_cases s : ∃ i, n ∉ A i
      · rw [show h n = Nat.find s + 1 from dite_eq_left s] at he
        exact (Nat.succ.inj he) ▸ Nat.find_spec s
      · simp [h, s] at he
  · intro H
    by_contra hsmall
    apply hbad
    refine ⟨_, Ultrafilter.compl_mem_iff_notMem.mpr hsmall, ?_⟩
    intro i
    obtain ⟨k, hk⟩ := initial_bound H (i+1)
    refine ⟨k, ?_⟩
    intro n hn hlarge
    change ¬ H (h n) < n at hlarge
    by_contra hnA
    have s : ∃ j, n ∉ A j := ⟨i, hnA⟩
    have hl : h n ≤ i + 1 := by
      rw [show h n = Nat.find s + 1 from dite_eq_left s]
      exact Nat.succ_le_succ (Nat.find_min' s hnA)
    exact hlarge (lt_of_lt_of_le (hk _ hl) hn)

/-- Each list coordinate is taken cofinally, with a bound allowed to depend on
the preceding coordinates. The zero-fold filter is concentrated at the empty list. -/
def nestedTail : ℕ → Filter (List ℕ)
  | 0 => pure []
  | r + 1 => Filter.bind (atTop : Filter ℕ) fun n =>
      Filter.map (List.cons n) (nestedTail r)

theorem nestedTail_cons {r : ℕ} {P : List ℕ → Prop} :
    (∀ᶠ l in nestedTail (r + 1), P l) ↔
      ∀ᶠ n in atTop, ∀ᶠ l in nestedTail r, P (n :: l) := by
  rw [nestedTail]
  rfl

theorem nestedTail_append {r : ℕ} {P : List ℕ → Prop} :
    (∀ᶠ l in nestedTail (r + 1), P l) ↔
      ∀ᶠ l in nestedTail r, ∀ᶠ n in atTop, P (l ++ [n]) := by
  induction r generalizing P with
  | zero => rfl
  | succ r ih =>
    rw [nestedTail_cons, nestedTail_cons]
    exact eventually_congr (Eventually.of_forall fun n =>
      ih (P := fun l => P (n :: l)))

/-- Every finite cascade of cofinite limits is realized by one image of a free
ultrafilter if none of its images is a P-point. -/
theorem nestedTail_image_of_no_image (r : ℕ) {V : Ultrafilter ℕ} (hV : Free V)
    (hNP : ∀ f : ℕ → ℕ, ¬ PPoint (V.map f)) :
    ∃ d : ℕ → List ℕ, ∀ P : List ℕ → Prop,
      (∀ᶠ l in nestedTail r, P l) → ∀ᶠ m in V, P (d m) := by
  induction r generalizing V with
  | zero =>
    refine ⟨fun _ => [], ?_⟩
    intro P hp
    rw [nestedTail, eventually_pure] at hp
    exact Eventually.of_forall fun _ => hp
  | succ r ih =>
    obtain ⟨h, hf, hs⟩ := exists_slow hV (by simpa using hNP id)
    obtain ⟨d, hd⟩ := ih hf (fun f => by
      rw [Ultrafilter.map_map]
      exact hNP (f ∘ h))
    refine ⟨fun m => d (h m) ++ [m], ?_⟩
    intro P hp
    have hy : ∀ᶠ m in V, ∀ᶠ n in atTop, P (d (h m) ++ [n]) :=
      hd (fun l => ∀ᶠ n in atTop, P (l ++ [n])) (nestedTail_append.mp hp)
    have bound : ∀ i, ∃ b, (∀ᶠ n in atTop, P (d i ++ [n])) →
        ∀ n ≥ b, P (d i ++ [n]) := by
      intro i
      by_cases hgood : ∀ᶠ n in atTop, P (d i ++ [n])
      · obtain ⟨b, hb⟩ := eventually_atTop.mp hgood
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h' => (hgood h').elim⟩
    choose H hH using bound
    have hslow : ∀ᶠ m in V, H (h m) < m := hs H
    exact (hy.and hslow).mono fun m hm => hH (h m) hm.1 m (le_of_lt hm.2)

theorem nestedTail_image
    (hNP : ∀ U : Ultrafilter ℕ, Free U → ¬ PPoint U)
    (r : ℕ) {V : Ultrafilter ℕ} (hV : Free V) :
    ∃ d : ℕ → List ℕ, ∀ P : List ℕ → Prop,
      (∀ᶠ l in nestedTail r, P l) → ∀ᶠ m in V, P (d m) :=
  nestedTail_image_of_no_image r hV (fun _ hp => hNP _ hp.1 hp)

/-- Truncate each output bit to queries whose whole read window is already in the past. -/
theorem Slow.truncate {W : Ultrafilter ℕ} {h : ℕ → ℕ} (hs : Slow W h)
    {F : Set ℕ → Set ℕ} (hF : Reads F) :
    ∃ G, Strict G ∧ ∀ x, F x ∈ W.map h ↔ G x ∈ W := by
  choose L hL using hF
  refine ⟨fun x => {n | L (h n) < n ∧ h n ∈ F x}, ?_, ?_⟩
  · intro n x y hxy
    exact and_congr_right fun hn =>
      hL (h n) x y fun i hi => hxy i (lt_trans hi hn)
  · intro x
    rw [Ultrafilter.mem_map]
    exact ⟨fun hx => inter_mem (hs.2 L) hx, fun hx => mem_of_superset hx fun _ ht => ht.2⟩

/-- Uniform strict tests with iterated cofinite bounds on the number quantifiers. -/
def Approximated (W : Ultrafilter ℕ) (r : ℕ) (D : Set ℕ → Prop) : Prop :=
  ∃ K : List ℕ → Set ℕ → Set ℕ, (∀ l, Strict (K l)) ∧
    ∀ x, ∀ᶠ l in nestedTail r, D x ↔ K l x ∈ W

theorem Approximated.neg {W : Ultrafilter ℕ} {r : ℕ} {D : Set ℕ → Prop}
    (hd : Approximated W r D) : Approximated W r (fun x => ¬ D x) := by
  obtain ⟨K, hk, he⟩ := hd
  refine ⟨fun l x => (K l x)ᶜ, ?_, ?_⟩
  · intro l n x y hxy
    exact not_congr (hk l n x y hxy)
  · intro x
    exact (he x).mono fun _ hl =>
      (not_congr hl).trans Ultrafilter.compl_mem_iff_notMem.symm

private theorem eventually_bounded_exists (P : ℕ → Prop) :
    ∀ᶠ b : ℕ in atTop, (∃ n, P n) ↔ ∃ n : Fin (b + 1), P n := by
  by_cases h : ∃ n, P n
  · obtain ⟨n, hn⟩ := h
    exact (eventually_ge_atTop n).mono fun b hb =>
      ⟨fun _ => ⟨⟨n, Nat.lt_succ_of_le hb⟩, hn⟩, fun _ => ⟨n, hn⟩⟩
  · exact Eventually.of_forall fun _ =>
      ⟨fun H => (h H).elim, fun ⟨i, hi⟩ => ⟨i, hi⟩⟩

theorem Approximated.sup {W : Ultrafilter ℕ} {r : ℕ} {D : ℕ → Set ℕ → Prop}
    (hd : ∀ i, Approximated W r (D i)) :
    Approximated W (r+1) (fun x => ∃ i, D i x) := by
  unfold Approximated at hd
  choose K hk he using hd
  refine ⟨fun l x => {t | ∃ i : Fin (l.headD 0 + 1), t ∈ K i l.tail x}, ?_, ?_⟩
  · intro l t x y hxy
    exact exists_congr fun i => hk i l.tail t x y hxy
  · intro x
    apply nestedTail_cons.mpr
    apply (eventually_bounded_exists (fun i => D i x)).mono
    intro b hb
    have good : ∀ᶠ l in nestedTail r, ∀ i : Fin (b+1), D i x ↔ K i l x ∈ W :=
      eventually_all.mpr fun i => he i x
    apply good.mono
    intro l hl
    refine hb.trans ((exists_congr hl).trans ?_)
    exact (Ultrafilter.eventually_exists_iff (f := W)
      (P := fun i : Fin (b+1) => fun t => t ∈ K i l x)).symm

theorem Red.approximated {W : Ultrafilter ℕ} {h : ℕ → ℕ} {r : ℕ}
    {D : Set ℕ → Prop} (hr : Red (W.map h) r D) (hs : Slow W h) :
    Approximated W r D := by
  induction hr with
  | query F hF =>
    obtain ⟨G, hg, he⟩ := hs.truncate hF
    exact ⟨fun _ => G, fun _ => hg, fun x => Eventually.of_forall fun _ => he x⟩
  | sup _ _ ih => exact Approximated.sup ih
  | inf D _ ih =>
    have hd := Approximated.sup (D := fun i x => ¬ D i x) (fun i => (ih i).neg)
    simpa only [not_exists, not_not] using hd.neg

/-- The first factor supplies the cofinite bounds, while the second enforces the
strict read convention. Pulling both coordinates back preserves strictness since
the second coordinate never exceeds the original index. -/
theorem strict_reduction_of_no_image {p V W : Ultrafilter ℕ} {a b h : ℕ → ℕ} {r : ℕ}
    {D : Set ℕ → Prop} (hNP : ∀ f : ℕ → ℕ, ¬ PPoint (V.map f))
    (hV : Free V)
    (hprod : ∀ R : Set (ℕ × ℕ), Product V W R ↔ (fun n => (a n, b n)) ⁻¹' R ∈ p)
    (hb : ∀ n, b n ≤ n) (hs : Slow W h) (hr : Red (W.map h) r D) :
    ∃ K, Strict K ∧ ∀ x, D x ↔ K x ∈ p := by
  obtain ⟨F, hf, he⟩ := hr.approximated hs
  obtain ⟨d, hd⟩ := nestedTail_image_of_no_image r hV hNP
  refine ⟨fun x => {n | b n ∈ F (d (a n)) x}, ?_, ?_⟩
  · intro n x y hxy
    exact hf _ (b n) x y fun i hi => hxy i (lt_of_lt_of_le hi (hb n))
  · intro x
    have hlim : ∀ᶠ m in V, D x ↔ F (d m) x ∈ W := hd _ (he x)
    have hw : D x ↔ ∀ᶠ m in V, F (d m) x ∈ W := by
      rw [← eventually_congr hlim, eventually_const]
    exact hw.trans (hprod {z | z.2 ∈ F (d z.1) x})

theorem strict_reduction {p V W : Ultrafilter ℕ} {a b h : ℕ → ℕ} {r : ℕ}
    {D : Set ℕ → Prop} (hNP : ∀ U : Ultrafilter ℕ, Free U → ¬ PPoint U)
    (hV : Free V)
    (hprod : ∀ R : Set (ℕ × ℕ), Product V W R ↔ (fun n => (a n, b n)) ⁻¹' R ∈ p)
    (hb : ∀ n, b n ≤ n) (hs : Slow W h) (hr : Red (W.map h) r D) :
    ∃ K, Strict K ∧ ∀ x, D x ↔ K x ∈ p :=
  strict_reduction_of_no_image (fun _ hp => hNP _ hp.1 hp) hV hprod hb hs hr

end Idempotent_Ultrafilters
