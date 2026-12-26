module

public import Idempotent_Ultrafilters.MassFiniteCover
public import Idempotent_Ultrafilters.MassSandwich
public import Idempotent_Ultrafilters.MassCompact

/-! # Increasing windows evaluated according to a finite pattern -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter
open scoped symmDiff Topology

variable {X C : V} {w v : V → ℝ} {R : ℕ → ℕ → V} {ι : Type*}

/-- First take a sufficiently long finite window, then make its
approximation as accurate as necessary. -/
def Exhausts (v : V → ℝ) (R : ℕ → ℕ → V) :=
  ∀ ε : ℝ, 0 < ε → ∃ n, ∀ᶠ i in atTop, 1 - ε < v (R n i)

/-- For each possible value of the fresh bits there is an old event
describing success. The pattern itself need not belong to the old algebra. -/
structure Window (M : Set V) (X C : V) (w : V → ℝ) (R : ℕ → ℕ → V) (ι : Type*) where
  choose : V → ι
  old : ι → ℕ → V
  stream : ∀ b n, Stream C w (old b n)
  inc : ∀ b n m, n ≤ m → ∀ i, readAt (old b n) i ⊆ readAt (old b m) i
  inside : ∀ n i, R n i ∈ M
  spec : ∀ n i x, x ∈ R n i ↔ x ∈ X ∧ x ∈ readAt (old (choose x) n) i

namespace Window

variable (r : Window M X C w R ι)

include r in
theorem mono (n m : ℕ) (nm : n ≤ m) (i : ℕ) : R n i ⊆ R m i := by
  intro x hx
  rw [r.spec] at hx ⊢
  exact ⟨hx.1,r.inc _ n m nm i hx.2⟩

variable [Finite ι] (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w)

include r h alg hw in
theorem tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m ≥ n, ∀ᶠ i in atTop,
      ∀ v, Charge M X v → (∀ A ∈ C, v A = w A) → v (R m i) - v (R n i) < ε := by
  obtain ⟨δ,hd,est⟩ := small_cover (M := M) (X := X) (ι := ι) he
  filter_upwards [sandwich_finite h alg hw r.stream r.inc hd] with n hn
  intro m nm
  filter_upwards [hn m nm] with i hi
  intro v hv eq
  rw [← hv.diff_of_subset h (r.inside m i) (r.inside n i) (r.mono n m nm i)]
  let B := fun b => readAt (r.old b m) i \ readAt (r.old b n) i
  have mb (b) : B b ∈ C :=
    alg.diff _ ((r.stream b m).2.1 i) _ ((r.stream b n).2.1 i)
  apply est h v hv _ B (internal_diff h (r.inside m i) (r.inside n i))
    (fun b => h.transitive alg.family (mb b))
  · intro x hx
    obtain ⟨xm,xn⟩ := ZFSet.mem_sdiff.mp hx
    obtain ⟨mx,ex⟩ := (r.spec m i x).mp xm
    exact ⟨r.choose x,ZFSet.mem_sdiff.mpr ⟨ex,fun e => xn ((r.spec n i x).mpr ⟨mx,e⟩)⟩⟩
  · intro b
    rw [eq _ (mb b)]
    exact hi b

include r h alg in
theorem accurate (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      ∀ v, Charge M X v → (∀ A ∈ C, v A = w A) → |v (R n i) - v (R n j)| < ε := by
  obtain ⟨δ,hd,est⟩ := small_cover (M := M) (X := X) (ι := ι) he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hd
  have small (b : ι) : ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      w (readAt (r.old b n) i ∆ readAt (r.old b n) j) < δ := by
    obtain ⟨m,hm⟩ := (r.stream b n).2.2 k
    filter_upwards [eventually_ge_atTop m] with i hi
    filter_upwards [eventually_ge_atTop m] with j hj
    exact (hm i hi j hj).trans (by simpa only [frac,Nat.cast_one] using hk)
  filter_upwards [eventually_all.mpr small] with i hi
  filter_upwards [eventually_all.mpr hi] with j hj
  intro v hv eq
  apply lt_of_le_of_lt (hv.abs_sub_le h (r.inside n i) (r.inside n j))
  let B := fun b => readAt (r.old b n) i ∆ readAt (r.old b n) j
  have mb (b) : B b ∈ C := by
    have a := (r.stream b n).2.1
    exact alg.join _ (alg.diff _ (a i) _ (a j)) _ (alg.diff _ (a j) _ (a i))
  apply est h v hv _ B (internal_symm h (r.inside n i) (r.inside n j))
    (fun b => h.transitive alg.family (mb b))
  · intro x hx
    rw [mem_symm,r.spec,r.spec] at hx
    refine ⟨r.choose x,mem_symm.mpr ?_⟩
    tauto
  · intro b
    rw [eq _ (mb b)]
    exact hj b

include r h alg hw in
theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ v, Charge M X v → (∀ A ∈ C, v A = w A) →
      (∃ m, ∀ᶠ j in atTop, 1 - ε < v (R m j)) → 1 - 3 * ε < v (R n i) := by
  filter_upwards [r.tail h alg hw he] with n hn
  filter_upwards [r.accurate h alg n he] with i hi
  rintro v hv eq ⟨m,hm⟩
  obtain ⟨j,hj,ej,aj⟩ := (hm.and ((hn (max n m) (le_max_left _ _)).and hi)).exists
  have le := hv.mono h (r.inside m j) (r.inside (max n m) j)
    (r.mono m _ (le_max_right _ _) j)
  linarith [ej v hv eq,(abs_lt.mp (aj v hv eq)).1]

include r h alg hw in
/-- The approximating laws may solve only finite lists of requirements,
and may choose different windows for the same error tolerance. -/
theorem limit {α : Type*} {l : Filter α} [NeBot l] {z : V → ℝ} {v : α → V → ℝ}
    (ok : ∀ᶠ j in l, Charge M X (v j) ∧ ∀ A ∈ C, v j A = w A)
    (cv : ∀ A ∈ M, Tendsto (fun j => v j A) l (𝓝 (z A)))
    (sol : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∃ m, ∀ᶠ i in atTop, 1 - ε < v j (R m i)) :
    Exhausts z R := by
  intro ε he
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨n,hn⟩ := (r.uniform h alg hw hd).exists
  refine ⟨n,hn.mono fun i hi => ?_⟩
  apply lt_of_lt_of_le (show 1 - ε < 1 - 3 * (ε / 4) by linarith)
  exact ge_of_tendsto (cv _ (r.inside n i))
    ((ok.and (sol _ hd)).mono fun j hj => (hi _ hj.1.1 hj.1.2 hj.2).le)

end Window

end Idempotent_Ultrafilters.Universe.Mass
