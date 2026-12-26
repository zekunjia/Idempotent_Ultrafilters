module

public import Idempotent_Ultrafilters.MassCutCode
public import Idempotent_Ultrafilters.MassCutSum

/-! # A total reader for tables of probability cuts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

/-- Ignore entries outside the rational unit interval. Inserting zero
ensures that an empty section still has a nonempty set of approximants. -/
def approximants (code x : V) : Set ℝ :=
  {r | r = 0 ∨ ∃ i j : ℕ, r = frac i j ∧ frac i j < 1 ∧
    ZFSet.pair x (ZFSet.pair (nat i) (nat j)) ∈ code}

noncomputable def readWeight (code x : V) : ℝ := sSup (approximants code x)

private theorem one_upper (code x : V) : 1 ∈ upperBounds (approximants code x) := by
  rintro _ (rfl | ⟨i,j,rfl,e,_⟩)
  · exact zero_le_one
  · exact e.le

theorem readWeight_bounds (code x : V) : readWeight code x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csSup ⟨1,one_upper code x⟩ (Or.inl rfl),
    csSup_le (show (approximants code x).Nonempty from ⟨0,Or.inl rfl⟩)
      (fun _ h => one_upper code x h)⟩

/-- The comparison test works even when the coded rationals fail to form
a downward closed family. -/
theorem lt_readWeight_iff {r : ℝ} (hr : 0 ≤ r) (code x : V) :
    r < readWeight code x ↔ ∃ i j : ℕ, r < frac i j ∧ frac i j < 1 ∧
      ZFSet.pair x (ZFSet.pair (nat i) (nat j)) ∈ code := by
  constructor
  · intro lt
    obtain ⟨u,hu,eu⟩ := exists_lt_of_lt_csSup
      (show (approximants code x).Nonempty from ⟨0,Or.inl rfl⟩) lt
    rcases hu with rfl | ⟨i,j,rfl,e,c⟩
    · exact (hr.not_gt eu).elim
    · exact ⟨i,j,eu,e,c⟩
  · rintro ⟨i,j,e,b,c⟩
    exact lt_of_lt_of_le e (le_csSup ⟨1,one_upper code x⟩ (Or.inr ⟨i,j,rfl,b,c⟩))

variable {M : Set V} {k : ℕ}

theorem readWeight_cut (h : TransitiveZF M) {c x : Env k → V}
    (hc : Term M c) (hx : Term M x) : Cut M fun v => readWeight (c v) (x v) where
  nonneg _ _ := (readWeight_bounds ..).1
  lower {l} σ {i j} hi hj := by
    have d : Definable M fun v => ∃ a b : ℕ, frac (i v) (j v) < frac a b ∧
        frac a b < 1 ∧ ZFSet.pair (x (v ∘ σ)) (ZFSet.pair (nat a) (nat b)) ∈ c (v ∘ σ) := by
      apply exNat h
      apply exNat h
      have a := ((first M l).num h).lift
      have b := (first M (l+1)).num h
      have q := Cut.fraction h a b
      exact (q.lower id hi.lift.lift hj.lift.lift).and
        ((q.lt (Cut.one h) h).and
          ((hc.reindex σ).weaken.weaken.relation (hx.reindex σ).weaken.weaken (a.pair b h) h))
    exact d.congr fun v hv => (lt_readWeight_iff ((Cut.fraction h hi hj).nonneg v hv) _ _).symm

theorem readWeight_internal (h : TransitiveZF M) {code : V} (hc : code ∈ M) :
    Internal M (readWeight code) :=
  fun hx => readWeight_cut h (Term.param hc) hx

theorem readWeight_eq {code x : V} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (valid : ∀ i j : ℕ, ZFSet.pair x (ZFSet.pair (nat i) (nat j)) ∈ code ↔ frac i j < r) :
    readWeight code x = r := by
  apply le_antisymm
  · apply csSup_le (show (approximants code x).Nonempty from ⟨0,Or.inl rfl⟩)
    rintro _ (rfl | ⟨i,j,rfl,_,e⟩)
    · exact hr.1
    · exact ((valid i j).mp e).le
  · by_contra! e
    have nn := (readWeight_bounds code x).1
    obtain ⟨i,j,a,b⟩ := between nn e
    exact (lt_irrefl _) ((lt_readWeight_iff nn code x).mpr
      ⟨i,j,a,b.trans_le hr.2,(valid i j).mpr b⟩)

end Idempotent_Ultrafilters.Universe.Mass
