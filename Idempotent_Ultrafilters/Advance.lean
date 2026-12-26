module

public import Idempotent_Ultrafilters.Frames

/-!
# Extending simultaneous predictions

For each coordinate, first secure the current tests on a bounded interval,
then extend the string of answers by one bit. Finitely many stabilization
requirements admit a single new cutoff for both coordinates.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter List

def Generic (T : Test) (z : Input) : Prop :=
  ∀ (j : Bool) (a : Block) (s : List Bool), DensePair T.c a s → Fits a (coord z j) →
    ∃ (b : Block) (d : Bool), a <+: b ∧ Fits b (coord z j) ∧ DensePair T.c b (s ++ [d])

variable {T : Test} {z : Input} {p : Frame}

private theorem advance_coord (hz : Generic T z) (hp : Ready T p) (hal : Aligned p z)
    (cut : ℕ) (j : Bool) :
    ∃ (a : Block) (s : List Bool) (t : Block),
      Fits a (coord z j) ∧ DensePair T.c a s ∧ a <+: t ∧
      (∀ i : ℕ, ∀ h : i < s.length, s[i]'h = T.c t i) ∧
      p.a j <+: a ∧ p.s j <+: s ∧ (p.s j).length < s.length ∧
      (p.a j).length < a.length ∧
      ∀ A : Set ℕ, (∀ i, i < a.length → (i ∈ A ↔ i ∈ sample a)) →
        ∀ i, i < (p.s j).length → ∀ n, n < cut →
          (n ∈ T.H i A ↔ n ∈ T.H i (sample (p.t j))) := by
  have hread : ∀ᶠ l : ℕ in atTop, ∀ i : Fin (p.s j).length, ∀ A B : Set ℕ,
      (∀ m, m < l → (m ∈ A ↔ m ∈ B)) →
        ∀ n, n < cut → (n ∈ T.H i A ↔ n ∈ T.H i B) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨k, hk⟩ := (T.reads i).bound cut
    filter_upwards [eventually_ge_atTop k] with l hkl A B hAB
    exact hk A B fun m hm => hAB m (hm.trans_le hkl)
  obtain ⟨l, hl, htest⟩ := ((eventually_gt_atTop (p.a j).length).and hread).exists
  obtain ⟨b, hpb, hbx, hlb, htest'⟩ := extend_sample (hal j) (hp j).2.1 l
  obtain ⟨a, d, hba, hax, hpair⟩ := hz j b (p.s j) ((hp j).1.mono hpb) hbx
  obtain ⟨t, hat, ht⟩ := hpair a (prefix_refl _)
  refine ⟨a, p.s j ++ [d], t, hax, hpair, hat, ht, hpb.trans hba, prefix_append _ _,
    by simp, hl.trans_le (hlb.trans hba.length_le), ?_⟩
  intro A hA i hi
  refine htest ⟨i,hi⟩ A (sample (p.t j)) ?_
  intro m hm
  exact (hA m (hm.trans_le (hlb.trans hba.length_le))).trans (htest' a hba m hm)

/-- Grow the input blocks and output strings while preserving the tests
at all indices below the supplied cutoff. -/
theorem advance (hz : Generic T z) (hp : Ready T p) (hal : Aligned p z)
    (cut : ℕ) : ∃ q, Next T p cut q ∧ Aligned q z := by
  choose a s t h using advance_coord hz hp hal cut
  have hstable : ∀ᶠ n : ℕ in atTop, ∀ j : Bool, ∀ i : Fin (s j).length,
      n ∈ T.X → (n ∈ T.H i (sample (t j)) ↔ T.c (t j) i = true) :=
    eventually_all.mpr fun j => eventually_all.mpr fun i => T.stable (t j) i
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((eventually_gt_atTop cut).and hstable)
  refine ⟨⟨n, a, s, t⟩, ⟨?_, (hn n le_rfl).1, fun j => (h j).2.2.2.2⟩,
    fun j => (h j).1⟩
  intro j
  refine ⟨(h j).2.1, (h j).2.2.1, ?_⟩
  intro i hi m hm hx
  have he : (s j)[i] = T.c (t j) i := (h j).2.2.2.1 i hi
  exact ((hn m hm).2 j ⟨i,hi⟩ hx).trans (iff_of_eq (congrArg (· = true) he.symm))

end Idempotent_Ultrafilters.Rows
