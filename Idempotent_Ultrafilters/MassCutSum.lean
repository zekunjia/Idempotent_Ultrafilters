module

public import Idempotent_Ultrafilters.MassCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Addition and nonnegative differences of definable lower cuts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {k : ℕ} {f g : Env k → ℝ}

theorem Cut.zero (h : TransitiveZF M) : Cut M (fun _ : Env k => 0) := by
  simpa only [frac,Nat.cast_zero,zero_div] using
    (Cut.fraction h (i := fun _ : Env k => 0) (j := fun _ => 0)
      (Term.param (nat_mem_model h 0)) (Term.param (nat_mem_model h 0)))

theorem Cut.one (h : TransitiveZF M) : Cut M (fun _ : Env k => 1) := by
  simpa only [frac,Nat.cast_zero,Nat.cast_one,zero_add,div_one] using
    (Cut.fraction h (i := fun _ : Env k => 1) (j := fun _ => 0)
      (Term.param (nat_mem_model h 1)) (Term.param (nat_mem_model h 0)))

theorem frac_add (a b c d : ℕ) : frac a b + frac c d =
    frac (a * (d+1) + c * (b+1)) (b*d + b + d) := by
  simp only [frac,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  field_simp
  ring

/-- Zero is admitted alongside the strict lower approximants. In particular,
the collection of approximants is nonempty even for a zero charge. -/
private theorem lower_point {r x : ℝ} (e : r < x) :
    ∃ a b, (frac a b < x ∨ a = 0) ∧ r < frac a b := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0,0,Or.inr rfl,by simpa [frac]⟩
  obtain ⟨a,b,hr',hx⟩ := between hr e
  exact ⟨a,b,Or.inl hx,hr'⟩

private theorem lower_bound {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (e : frac a b < x ∨ a = 0) :
    frac a b ≤ x := by
  rcases e with e | rfl
  · exact e.le
  · simpa [frac]

private theorem sum_iff {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r < x + y ↔ ∃ a b c d : ℕ, (frac a b < x ∨ a = 0) ∧
      (frac c d < y ∨ c = 0) ∧ r < frac a b + frac c d := by
  constructor
  · intro e
    obtain ⟨a,b,ax,ea⟩ := lower_point (show r - y < x by linarith)
    obtain ⟨c,d,cy,ec⟩ := lower_point (show r - frac a b < y by linarith)
    exact ⟨a,b,c,d,ax,cy,by linarith⟩
  · rintro ⟨a,b,c,d,ax,cy,e⟩
    exact lt_of_lt_of_le e (add_le_add (lower_bound hx ax) (lower_bound hy cy))

private theorem lower_def (h : TransitiveZF M) (cf : Cut M f)
    {a b : Env k → ℕ} (ha : Number M a) (hb : Number M b) :
    Definable M fun v => frac (a v) (b v) < f v ∨ a v = 0 :=
  (cf.lower id ha hb).or ((ha.eq (Term.param (nat_mem_model h 0))).congr fun _ _ =>
    nat_inj.eq_iff)

theorem Cut.add (cf : Cut M f) (cg : Cut M g) (h : TransitiveZF M) :
    Cut M (fun v => f v + g v) where
  nonneg v hv := add_nonneg (cf.nonneg v hv) (cg.nonneg v hv)
  lower {l} σ {i j} hi hj := by
    have hd : Definable M fun v => ∃ a b c d : ℕ,
        (frac a b < f (v ∘ σ) ∨ a = 0) ∧ (frac c d < g (v ∘ σ) ∨ c = 0) ∧
        frac (i v) (j v) < frac a b + frac c d := by
      apply exNat h
      apply exNat h
      apply exNat h
      apply exNat h
      have a := ((first M l).num h).lift.lift.lift
      have b := ((first M (l+1)).num h).lift.lift
      have c := ((first M (l+2)).num h).lift
      have d := (first M (l+3)).num h
      apply (lower_def h (cf.reindex σ).weaken.weaken.weaken.weaken a b).and
      apply (lower_def h (cg.reindex σ).weaken.weaken.weaken.weaken c d).and
      have p := plus h (times h a (d.succ h)) (times h c (b.succ h))
      have q := plus h (plus h (times h b d) b) d
      exact ((Cut.fraction h p q).lower id hi.lift.lift.lift.lift hj.lift.lift.lift.lift).congr
        fun _ _ => by rw [frac_add]; rfl
    exact hd.congr fun v hv =>
      (sum_iff ((cf.reindex σ).nonneg v hv) ((cg.reindex σ).nonneg v hv)).symm

/-- Strict comparisons with nonnegative rationals ignore the lower branch
of the maximum, including when both charges coincide. -/
theorem Cut.sub (cf : Cut M f) (cg : Cut M g) (h : TransitiveZF M) :
    Cut M (fun v => max 0 (f v - g v)) where
  nonneg _ _ := le_max_left _ _
  lower σ i j hi hj := by
    apply (((Cut.fraction h hi hj).add (cg.reindex σ) h).lt (cf.reindex σ) h).congr
    intro v hv
    have n := (Cut.fraction h hi hj).nonneg v hv
    exact lt_sub_iff_add_lt.symm.trans (by rw [lt_max_iff,or_iff_right (not_lt.mpr n)])

theorem Cut.difference (cf : Cut M f) (cg : Cut M g) (h : TransitiveZF M)
    (e : ∀ v, (∀ i, v i ∈ M) → g v ≤ f v) :
    Cut M (fun v => f v - g v) where
  nonneg v hv := sub_nonneg.mpr (e v hv)
  lower σ _ _ hi hj := by
    apply ((cf.sub cg h).lower σ hi hj).congr
    intro v hv
    rw [max_eq_right (sub_nonneg.mpr (e (v ∘ σ) (fun i => hv (σ i))))]

end Idempotent_Ultrafilters.Universe.Mass
