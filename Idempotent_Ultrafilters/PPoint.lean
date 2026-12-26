module

public import Idempotent_Ultrafilters.Schedule
public import Idempotent_Ultrafilters.Limit
public import Idempotent_Ultrafilters.Advance
public import Idempotent_Ultrafilters.Category

/-! # P-points cannot decide ordered products by finite-depth queries. -/

@[expose] public section

namespace Idempotent_Ultrafilters

open Filter Set

namespace Rows

def lane (f : Pick) (z : Input) (b : Bool) (k : ℕ) : Frame :=
  if b then (run f k z).2 else (run f k z).1

theorem same_lane {T : Test} {z : Input} {f : Pick} {U V : Ultrafilter ℕ}
    {D : Set ℕ → Prop} (hu : Free U) (hd : TailRule D V) (hx : T.X ∈ U) (h : Advances T z f) :
    ∃ b : Bool, ∀ j : Bool, ∃ A : Set ℕ,
      (D A ↔ {i | coord z j i = true} ∈ V) ∧
      answers U T.H A = predict (lane f z b) j := by
  let p := lane f z false
  let q := lane f z true
  have hv (k : ℕ) := run_valid h k
  have h₁ (k) : (p k).n < (q k).n := (hv k).2.2.2.2
  have hp (k) : Next T (p k) (q k).n (p (k+1)) :=
    (h _ _ (hv k).1 (hv k).2.1).1
  have h₂ (k) : (q k).n < (p (k+1)).n := (hp k).2.1
  have hq (k) : Next T (q k) (p (k+1)).n (q (k+1)) :=
    (h _ _ (hv k).2.2.1 (hv k).2.2.2.1).1
  rcases cover_bands (p := p) (q := q) hu h₁ h₂ with hl | hr
  · exact ⟨false, read_limit hu hd hx hl (fun k => (hv k).1) (fun k => (hv k).2.1)
      hp (fun k => (h₁ k).le)⟩
  · exact ⟨true, read_limit hu hd hx hr (fun k => (hv k).2.2.1) (fun k => (hv k).2.2.2.1)
      hq (fun k => (h₂ k).le)⟩

theorem no_tail_decoder {U V : Ultrafilter ℕ} {D : Set ℕ → Prop}
    (hu : Free U) (hv : Free V) (hd : TailRule D V)
    {T : Test} (hx : T.X ∈ U) {g : Bits → Prop} (hg : Regular g) :
    ¬ ∀ A, D A ↔ g (answers U T.H A) := by
  intro he
  obtain ⟨f,hf,hsel⟩ := pick_next T
  obtain ⟨O,hO,hgen⟩ := generic T.c
  let guesses := fun b j => {z : Input | g (predict (lane f z b) j)}
  have hgood : ∀ b j, BaireMeasurableSet (guesses b j) := by
    intro b j
    apply hg (fun z => predict (lane f z b) j)
    intro i
    exact run_pieces hf (i+1) {v | ((if b then v.2 else v.1).s j).getD i false = true}
  apply Cantor.no_two_guesses hv guesses hgood hO
  intro x hx' y hy
  let z : Input := (x,y)
  have hz : Generic T z := by
    intro j
    cases j
    · exact hgen x hx'
    · exact hgen y hy
  have ha : Advances T z f :=
    fun _ n hr hal => hsel _ n _ (advance hz hr hal n)
  obtain ⟨b,hb⟩ := same_lane hu hd hx ha
  have agree (j : Bool) : coord z j ∈ Cantor.accepted V ↔ z ∈ guesses b j := by
    obtain ⟨A,hm,hl⟩ := hb j
    exact hm.symm.trans ((he A).trans (iff_of_eq (congrArg g hl)))
  exact ⟨b,agree false,agree true⟩

theorem not_observed_product {U V W : Ultrafilter ℕ}
    (hp : PPoint U) (hv : Free V) (hw : Free W) :
    ¬ Observed U (fun x => x ∈ tensor V W) := by
  rintro ⟨H,g,hH,hg,he⟩
  obtain ⟨T,rfl,hx⟩ := common_test hp hH
  exact no_tail_decoder (T := T) hp.1 hv (tensor_rule V hw) hx hg he

end Rows

theorem PPoint.avoidsProducts {U : Ultrafilter ℕ} (hp : PPoint U) : AvoidsProducts U :=
  fun _ _ hv hw _ hr => Rows.not_observed_product hp hv hw (Rows.observed_of_red hr)

end Idempotent_Ultrafilters
