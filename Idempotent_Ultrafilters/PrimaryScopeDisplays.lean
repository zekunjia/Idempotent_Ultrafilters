module

public import Idempotent_Ultrafilters.PrimaryScopeRows

/-! # Continuous simultaneous displays and their Borel decisions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter Set Topology List

/-- The limiting decision for each coordinate is valid on every sufficiently
late band, before any ultrafilter chooses one of the sides. -/
theorem band_stability {T : Test} {z : Input} {p : ℕ → Frame} {cut : ℕ → ℕ}
    (hr : ∀ k, Ready T (p k)) (ha : ∀ k, Aligned (p k) z)
    (hn : ∀ k, Next T (p k) (cut k) (p (k+1)))
    (hc : ∀ k, (p k).n ≤ cut k) (j : Bool) (i : ℕ) :
    ∀ n, cut i ≤ n → n ∈ T.X → n ∈ band p cut →
      (n ∈ T.H i (support (realized p j)) ↔ predict p j i = true) := by
  have hcut : StrictMono cut :=
    strictMono_nat_of_lt_succ fun k => (hn k).2.1.trans_le (hc _)
  have len : StrictMono (fun k => ((p k).s j).length) :=
    strictMono_nat_of_lt_succ fun k => ((hn k).2.2 j).2.2.1
  obtain ⟨_,lim⟩ := realized_spec (fun k => ⟨cut k,hn k⟩) ha j
  rintro n hi hx ⟨k,hk,hc'⟩
  have lt : i < k := hcut.lt_iff_lt.mp (hi.trans_lt hc')
  have pref : (p (i+1)).s j <+: (p k).s j := by
    clear hk hc'
    induction k,lt using Nat.le_induction with
    | base => exact prefix_refl _
    | succ l _ ih => exact ih.trans (((hn l).2.2 j).2.1)
  have h₁ : i < ((p (i+1)).s j).length := len.id_le _
  have h₂ : i < ((p k).s j).length := lt.trans_le (len.id_le k)
  rw [((hn k).2.2 j).2.2.2.2 _ (lim (k+1)) i h₂ n hc', (hr k j).2.2 i h₂ n hk hx,
    predict, getD_eq_getElem?_getD, getElem?_eq_getElem h₁, Option.getD_some, pref.getElem h₁]

private theorem band_readout {T : Test} {z : Input} {p : ℕ → Frame} {cut : ℕ → ℕ}
    {U V : Ultrafilter ℕ} {D : Set ℕ → Prop} (hu : Free U)
    (hd : TailRule D V) (hx : T.X ∈ U) (hb : band p cut ∈ U)
    (hr : ∀ k, Ready T (p k)) (ha : ∀ k, Aligned (p k) z)
    (hn : ∀ k, Next T (p k) (cut k) (p (k+1)))
    (hc : ∀ k, (p k).n ≤ cut k) (j : Bool) :
    (D (support (realized p j)) ↔ {i | coord z j i = true} ∈ V) ∧
      answers U T.H (support (realized p j)) = predict p j := by
  refine ⟨(realized_spec (fun k => ⟨_,hn k⟩) ha j).1 _ _ hd,?_⟩
  funext i
  rw [Bool.eq_iff_iff]
  simp only [answers, decide_eq_true_eq]
  have h : ∀ᶠ n in U, n ∈ T.H i (support (realized p j)) ↔ predict p j i = true := by
    filter_upwards [hu.tail (cut i),hx,hb] with n hi he hl
    exact band_stability hr ha hn hc j i n hi he hl
  exact (eventually_congr h).trans eventually_const

theorem display_lane {T : Test} {z : Input} {f : Pick} {U V : Ultrafilter ℕ}
    {D : Set ℕ → Prop} (hu : Free U) (hd : TailRule D V) (hx : T.X ∈ U)
    (h : Advances T z f) :
    ∃ b : Bool, ∀ j : Bool,
      (D (support (display f b j z).1) ↔ {i | coord z j i = true} ∈ V) ∧
      answers U T.H (support (display f b j z).1) = (display f b j z).2 := by
  let p := lane f z false
  let q := lane f z true
  have v := run_valid h
  have e (k : ℕ) : (p k).n < (q k).n := (v k).2.2.2.2
  have a (k : ℕ) : Next T (p k) (q k).n (p (k+1)) :=
    (h _ _ (v k).1 (v k).2.1).1
  have d (k : ℕ) : (q k).n < (p (k+1)).n := (a k).2.1
  have b (k : ℕ) : Next T (q k) (p (k+1)).n (q (k+1)) :=
    (h _ _ (v k).2.2.1 (v k).2.2.2.1).1
  rcases cover_bands (p := p) (q := q) hu e d with l|r
  · exact ⟨false, band_readout hu hd hx l (fun k => (v k).1) (fun k => (v k).2.1)
      a (fun k => (e k).le)⟩
  · exact ⟨true, band_readout hu hd hx r (fun k => (v k).2.2.1) (fun k => (v k).2.2.2.1)
      b (fun k => (d k).le)⟩

/-- A single dense Gδ and schedule work simultaneously for every Borel
decision on the two displayed streams. The first stream may be read back
along any map, in particular the map encoding an arbitrary partition. -/
theorem continuous_readouts (T : Test) :
    ∃ (O : Set Bits) (f : Pick), IsGδ O ∧ Dense O ∧
      (∀ z ∈ O ×ˢ O, Advances T z f ∧ ∀ k, ∀ᶠ w in 𝓝 z, run f k w = run f k z) ∧
      ∀ b j, ContinuousOn (display f b j) (O ×ˢ O) ∧
        ∀ (g : ℕ → ℕ) (Γ : Set Input), MeasurableSet Γ →
          MeasurableSet {z ∈ O ×ˢ O | ((display f b j z).1 ∘ g,(display f b j z).2) ∈ Γ} := by
  classical
  obtain ⟨f,hf⟩ := stable_scheduler T
  obtain ⟨B,hB,hg⟩ := generic T.c
  obtain ⟨O,sub,hO,hd⟩ := mem_residual.mp hB
  have good : ∀ z ∈ O ×ˢ O, Advances T z f ∧ ∀ k, ∀ᶠ w in 𝓝 z, run f k w = run f k z := by
    intro z hz
    apply hf
    intro j
    cases j
    · exact hg _ (sub hz.1)
    · exact hg _ (sub hz.2)
  refine ⟨O,f,hO,hd,good,fun b j => ?_⟩
  have con : ContinuousOn (display f b j) (O ×ˢ O) :=
    fun z hz => (continuous_display (good z hz).2 b j).continuousWithinAt
  refine ⟨con,fun g Γ hΓ => ?_⟩
  let F := fun z : Input => (z.1 ∘ g,z.2)
  have cf : Continuous F :=
    (continuous_pi fun i => (continuous_apply (g i)).comp continuous_fst).prodMk continuous_snd
  have m := hO.measurableSet.prod hO.measurableSet
  have pre := ((cf.comp_continuousOn con).measurable_piecewise
    (continuousOn_const (c := (default : Input))) m) hΓ
  convert m.inter pre using 1
  ext z
  simp only [mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  exact and_congr_right fun hz => by rw [piecewise_eq_of_mem _ _ _ hz]; rfl

end Idempotent_Ultrafilters.Rows
