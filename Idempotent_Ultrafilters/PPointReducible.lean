module

public import Idempotent_Ultrafilters.PPoint
public import Idempotent_Ultrafilters.Prefix
public import Idempotent_Ultrafilters.AnalyticLimit
public import Idempotent_Ultrafilters.PrimarySelective
public import Idempotent_Ultrafilters.Slow

/-!
# Ultrafilters arithmetically reducible to a P-point

A free ultrafilter that is arithmetically reducible to a P-point is a P-point.
If the oracle is selective, it is the image of the oracle under a permutation of `ω`.

If the free ultrafilter `D` is not a P-point, `exists_slow` gives a slow quotient
`f`. The image of `D` under `n ↦ (f n, n)` decides rowwise eventually constant
sets by the image of `D` under `f`. This is excluded by `Rows.no_tail_decoder`.

For a selective oracle, `analytic_limit` puts the target in the family generated
by limits along the oracle. A P-point in such a family is always an image of
the oracle, even without selectivity, by a pseudointersection argument.
-/

@[expose] public section

namespace Idempotent_Ultrafilters

open Filter Set
open scoped Classical

private theorem Rows.bit_large (r : Rows.Row) {n : ℕ} (h : r.1.length ≤ n) :
    Rows.bit r n = r.2 := by
  rw [Rows.bit, List.getElem?_eq_none h, Option.getD_none]

/-- P-points are closed downwards under arithmetic reducibility. -/
theorem PPoint.of_arithReducible {U D : Ultrafilter ℕ} (hp : PPoint U) (hd : Free D)
    (hr : ArithReducible U (fun A : Set ℕ => A ∈ D)) : PPoint D := by
  by_contra hn
  obtain ⟨f, hfree, hslow⟩ := exists_slow hd hn
  let e : ℕ → ℕ := fun n => Nat.pair (f n) n
  have tail : Rows.TailRule (fun B => B ∈ D.map e) (D.map f) := by
    intro r
    change (∀ᶠ n in (D : Filter ℕ), Rows.bit (r (Nat.pair (f n) n).unpair.1)
      (Nat.pair (f n) n).unpair.2 = true) ↔ ∀ᶠ n in (D : Filter ℕ), (r (f n)).2 = true
    refine eventually_congr ?_
    filter_upwards [hslow (fun i => (r i).1.length)] with n hn
    simp only [Nat.unpair_pair, Rows.bit_large _ (Nat.le_of_lt hn)]
  obtain ⟨r, hred⟩ := (hr.reindex e).red
  obtain ⟨H, g, hH, hg, he⟩ := Rows.observed_of_red hred
  obtain ⟨T, rfl, hx⟩ := Rows.common_test hp hH
  exact Rows.no_tail_decoder (T := T) hp.1 hfree tail hx hg he

namespace Selective

/-- Relative to a P-point every arithmetic reduction has an analytic form. The relation
is hereditary: it is preserved when the witness shrinks modulo a finite set. -/
theorem analytic_of_red {U : UF} (hp : PPoint U) {r : ℕ} {D : Set ℕ → Prop}
    (h : Red U r D) : ∃ Γ : Bits → Bits → Prop, Analytic Γ ∧
      (∀ a y y', Γ a y → (∃ k, ∀ n, k ≤ n → y' n = true → y n = true) → Γ a y') ∧
      ∀ a, D (supp a) ↔ ∃ y, supp y ∈ U ∧ Γ a y := by
  induction h with
  | query F h =>
    refine ⟨fun a y => ∃ k, ∀ n, k ≤ n → y n = true → n ∈ F (supp a), ?_, ?_, ?_⟩
    · refine ⟨{t | ∀ n, t.2.2 0 ≤ n → t.2.1 n = true → n ∈ F (supp t.1)}, ?_, fun a y => ?_⟩
      · rw [ofPred_forall]
        refine isClosed_iInter fun n => ?_
        have hF : Continuous fun t : Bits × Bits × Witness => bits (F (support t.1)) n :=
          (continuous_apply n).comp (h.continuous.comp continuous_fst)
        have hc : Continuous fun t : Bits × Bits × Witness =>
            (t.2.2 0, t.2.1 n, bits (F (support t.1)) n) :=
          ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).prodMk
            (((continuous_apply n).comp (continuous_fst.comp continuous_snd)).prodMk hF)
        have := (isClosed_discrete {s : ℕ × Bool × Bool |
          s.1 ≤ n → s.2.1 = true → s.2.2 = true}).preimage hc
        convert this using 1
        ext t
        simp only [mem_ofPred_eq, mem_preimage, bits_true]
        exact Iff.rfl
      · exact ⟨fun ⟨k, hk⟩ => ⟨fun _ => k, hk⟩, fun ⟨z, hz⟩ => ⟨z 0, hz⟩⟩
    · rintro a y y' ⟨k, hk⟩ ⟨k', hk'⟩
      exact ⟨max k k', fun n hn hy => hk n (le_trans (le_max_left _ _) hn)
        (hk' n (le_trans (le_max_right _ _) hn) hy)⟩
    · intro a
      constructor
      · intro ha
        refine ⟨bits (F (supp a)), ?_, 0, fun n _ hn => (bits_true _ _).1 hn⟩
        exact mem_of_superset ha fun n hn => (bits_true _ _).2 hn
      · rintro ⟨y, hy, k, hk⟩
        exact mem_of_superset (inter_mem hy (hp.1.tail k)) fun n hn => hk n hn.2 hn.1
  | sup D _ ih =>
    choose Γ hΓ her hiff using ih
    refine ⟨fun a y => ∃ i, Γ i a y, ?_, fun a y y' ⟨i, hi⟩ hy => ⟨i, her i a y y' hi hy⟩, ?_⟩
    · choose Δ hΔ hd using hΓ
      refine ⟨⋂ i, ({t | t.2.2 0 = i}ᶜ ∪
        (fun t : Bits × Bits × Witness => (t.1, t.2.1, fun n => t.2.2 (n + 1))) ⁻¹' Δ i), ?_, ?_⟩
      · refine isClosed_iInter fun i => IsClosed.union ?_ ((hΔ i).preimage ?_)
        · have hc : Continuous fun t : Bits × Bits × Witness => t.2.2 0 :=
            (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
          exact ((isOpen_discrete {i}).preimage hc).isClosed_compl
        · exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
            (continuous_pi fun n =>
              (continuous_apply (n + 1)).comp (continuous_snd.comp continuous_snd)))
      · intro a y
        constructor
        · rintro ⟨i, hi⟩
          obtain ⟨z, hz⟩ := (hd i a y).1 hi
          refine ⟨fun n => Nat.casesOn n i z, mem_iInter.2 fun j => ?_⟩
          by_cases hij : i = j
          · subst hij; exact Or.inr hz
          · exact Or.inl hij
        · rintro ⟨z, hz⟩
          refine ⟨z 0, (hd _ a y).2 ⟨fun n => z (n + 1), ?_⟩⟩
          exact (mem_iInter.1 hz (z 0)).resolve_left fun h => h rfl
    · intro a
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨y, hy, h⟩ := (hiff i a).1 hi
        exact ⟨y, hy, i, h⟩
      · rintro ⟨y, hy, i, h⟩
        exact ⟨i, (hiff i a).2 ⟨y, hy, h⟩⟩
  | inf D _ ih =>
    choose Γ hΓ her hiff using ih
    refine ⟨fun a y => ∀ i, Γ i a y, ?_, fun a y y' h hy i => her i a y y' (h i) hy, ?_⟩
    · choose Δ hΔ hd using hΓ
      refine ⟨⋂ i, (fun t : Bits × Bits × Witness =>
        (t.1, t.2.1, fun n => t.2.2 (Nat.pair i n))) ⁻¹' Δ i, ?_, ?_⟩
      · refine isClosed_iInter fun i => (hΔ i).preimage ?_
        exact continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_pi fun n =>
            (continuous_apply (Nat.pair i n)).comp (continuous_snd.comp continuous_snd)))
      · intro a y
        constructor
        · intro h
          choose z hz using fun i => (hd i a y).1 (h i)
          refine ⟨fun k => z k.unpair.1 k.unpair.2, mem_iInter.2 fun i => ?_⟩
          simpa only [mem_preimage, Nat.unpair_pair] using hz i
        · rintro ⟨z, hz⟩ i
          exact (hd i a y).2 ⟨_, mem_iInter.1 hz i⟩
    · intro a
      constructor
      · intro h
        choose y hy hΓy using fun i => (hiff i a).1 (h i)
        obtain ⟨X, hX, hXy⟩ := hp.2 (fun i => supp (y i)) hy
        refine ⟨bits X, mem_of_superset hX fun n hn => (bits_true _ _).2 hn, fun i => ?_⟩
        obtain ⟨k, hk⟩ := hXy i
        exact her i a _ _ (hΓy i) ⟨k, fun n hn hnX => hk n hn ((bits_true _ _).1 hnX)⟩
      · rintro ⟨y, hy, h⟩ i
        exact (hiff i a).2 ⟨y, hy, h i⟩

/-- A P-point generated by limits along any ultrafilter `p` is an image of `p`. -/
theorem Generated.eq_map {p v : UF} (hg : Generated p v) (hv : PPoint v) :
    ∃ f : ℕ → ℕ, v = p.map f := by
  induction hg with
  | point n => exact absurd (show {n} ∈ (pure n : UF) from rfl) (hv.1 n)
  | @limit r f e _ ih =>
    by_cases hE : ∃ i, f i = r
    · obtain ⟨i, hi⟩ := hE
      obtain ⟨g, hg⟩ := ih i (hi ▸ hv)
      exact ⟨g, hi ▸ hg⟩
    -- One pseudointersection separates the limit from every free term.
    choose A hA hsep using fun i => separate (show r ≠ f i from fun h => hE ⟨i, h.symm⟩)
    obtain ⟨X, hX, hXA⟩ := hv.2 A hA
    have principal (i : ℕ) (hi : X ∈ f i) : ∃ n, f i = pure n := by
      apply point_of_not_free
      intro hf
      obtain ⟨k, hk⟩ := hXA i
      obtain ⟨n, ⟨hnX, hnA⟩, hn⟩ := Ultrafilter.nonempty_of_mem
        (inter_mem (inter_mem hi (hsep i)) (hf.tail k))
      exact hnA (hk n hn hnX)
    choose! k hk using principal
    refine ⟨k, Ultrafilter.ext fun A => ?_⟩
    rw [e, Ultrafilter.mem_map]
    change (∀ᶠ i in (p : Filter ℕ), A ∈ f i) ↔ ∀ᶠ i in (p : Filter ℕ), k i ∈ A
    apply eventually_congr
    filter_upwards [(e X).1 hX] with i hi
    rw [hk i hi, Ultrafilter.mem_pure]

/-- The free ultrafilters that are arithmetically reducible to a selective ultrafilter
are exactly its isomorphic copies. -/
theorem arithReducible_iff {p v : UF} (hp : IsSelective p) (hv : Free v) :
    ArithReducible p (fun A : Set ℕ => A ∈ v) ↔
      ∃ f : ℕ → ℕ, (∃ X ∈ p, InjOn f X) ∧ v = p.map f := by
  constructor
  · intro h
    have hpp := hp.selects.pPoint
    obtain ⟨r, hr⟩ := h.red
    obtain ⟨Γ, hΓ, _, he⟩ := analytic_of_red hpp hr
    obtain ⟨f, rfl⟩ := (analytic_limit hp hΓ he hv).1.eq_map (hpp.of_arithReducible hv h)
    refine ⟨f, ?_, rfl⟩
    obtain ⟨X, hX, hc | hi⟩ := hp.selects.2 f
    · obtain ⟨k, hk⟩ := hc
      exact absurd (show f ⁻¹' {k} ∈ p from mem_of_superset hX hk) (hv k)
    · exact ⟨X, hX, hi⟩
  · rintro ⟨f, _, rfl⟩
    refine ⟨[], fun _ x => x ∘ f, fun _ => continuous_pi fun i => continuous_apply (f i),
      fun x => Iff.rfl⟩

/-- If `f` is one-to-one on a member of the free ultrafilter `p`, its image of `p`
is also the image of `p` under a permutation of `ω`. -/
theorem exists_perm {p : UF} (hp : Free p) {f : ℕ → ℕ} {X : Set ℕ} (hX : X ∈ p)
    (hf : InjOn f X) : ∃ π : Equiv.Perm ℕ, p.map f = p.map π := by
  -- One half `Y` of `X` belongs to `p`. The other half `Z` keeps the complements infinite.
  obtain ⟨Y, Z, hY, hYX, hZX, hZ, hd⟩ : ∃ Y Z, Y ∈ p ∧ Y ⊆ X ∧ Z ⊆ X ∧ Z.Infinite ∧
      Disjoint Y Z := by
    have hi : X.Infinite := fun h => by
      obtain ⟨k, hk⟩ := h.bddAbove
      obtain ⟨n, hn, hn'⟩ := Ultrafilter.nonempty_of_mem (inter_mem hX (hp.tail (k + 1)))
      exact absurd (show k + 1 ≤ n from hn') (Nat.not_le.2 (Nat.lt_succ_of_le (hk hn)))
    have := hi.to_subtype
    let e : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet X
    have he : range e = X := Nat.orderEmbeddingOfSet_range X
    have sub (S : Set ℕ) : e '' S ⊆ X := he ▸ image_subset_range e S
    have even : (e '' {n | Even n}).Infinite :=
      infinite_of_injective_forall_mem (f := fun n => e (2 * n))
        (fun m n h => by have := e.injective h; omega) fun n => ⟨2 * n, ⟨n, two_mul n⟩, rfl⟩
    have odd : (e '' {n | Even n}ᶜ).Infinite :=
      infinite_of_injective_forall_mem (f := fun n => e (2 * n + 1))
        (fun m n h => by have := e.injective h; omega)
        fun n => ⟨2 * n + 1, Nat.not_even_two_mul_add_one n, rfl⟩
    have dis := (disjoint_compl_right (a := {n : ℕ | Even n})).image (e.injective.injOn (s := univ))
      (subset_univ _) (subset_univ _)
    have : e '' {n | Even n} ∪ e '' {n | Even n}ᶜ ∈ p := by
      rwa [← image_union, union_compl_self, image_univ, he]
    rcases Ultrafilter.union_mem_iff.1 this with h | h
    · exact ⟨_, _, h, sub _, sub _, odd, dis⟩
    · exact ⟨_, _, h, sub _, sub _, even, dis.symm⟩
  have : Infinite ↥Yᶜ := (hZ.mono hd.subset_compl_left).to_subtype
  have : Infinite ↥(f '' Y)ᶜ := by
    refine ((hZ.image (hf.mono hZX)).mono ?_).to_subtype
    rintro _ ⟨n, hn, rfl⟩ ⟨m, hm, h⟩
    exact disjoint_left.1 hd (hf (hYX hm) (hZX hn) h ▸ hm) hn
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ↥Yᶜ) (β := ↥(f '' Y)ᶜ)
  obtain ⟨π, hπ⟩ := (Equiv.Set.compl (Equiv.Set.imageOfInjOn f Y (hf.mono hYX))).symm e
  exact ⟨π, Ultrafilter.coe_injective
    (Filter.map_congr (eventually_of_mem hY fun n hn => (hπ ⟨n, hn⟩).symm))⟩

/-- Equivalently, they are the images of `p` under permutations of `ω`. -/
theorem arithReducible_iff_perm {p v : UF} (hp : IsSelective p) (hv : Free v) :
    ArithReducible p (fun A : Set ℕ => A ∈ v) ↔ ∃ π : Equiv.Perm ℕ, v = p.map π := by
  rw [arithReducible_iff hp hv]
  constructor
  · rintro ⟨f, ⟨X, hX, hf⟩, rfl⟩
    exact exists_perm hp.1 hX hf
  · rintro ⟨π, rfl⟩
    exact ⟨π, ⟨univ, univ_mem, π.injective.injOn⟩, rfl⟩

end Selective

end Idempotent_Ultrafilters
