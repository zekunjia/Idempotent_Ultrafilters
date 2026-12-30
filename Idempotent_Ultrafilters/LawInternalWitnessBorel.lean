module

public import Idempotent_Ultrafilters.LawInternalWitnessCode
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import all Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Normal form for Borel sample codes

An arbitrary Borel set has positive and negative codes, each a projection
of a Gδ. The proof also works for a single analytic set. It does not assert
that an arbitrary *external* Borel set has a code in a fixed small model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample

open Set Words Track Rel.Profile.Tag MeasureTheory
open scoped Classical

namespace NormalForm

theorem of_local {P : ℕ → Set ℕ → Prop}
    (loc : ∀ n a, P n a → ∃ k, ∀ b, (∀ i < k, i ∈ a ↔ i ∈ b) → P n b) :
    ∃ r, ∀ a, GCode r a ↔ ∀ n, P n a := by
  let hit := fun n c => ∀ b : Set ℕ, (∀ i < size c, i ∈ b ↔ entry c i = 1) → P n b
  let r := {m | ∃ n c, Bases.cell n c = m ∧ hit n c}
  refine ⟨r,fun a => forall_congr' fun n => ?_⟩
  constructor
  · rintro ⟨c,⟨i,j,e,d⟩,x⟩
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
    exact d a x
  intro p
  obtain ⟨k,hk⟩ := loc n a p
  obtain ⟨c,hc,d⟩ := node_exists (fun i => (Decidable.decide (i ∈ a)).toNat) k
  have g (i) (hi : i < size c) : i ∈ a ↔ entry c i = 1 := by
    rw [d i (hc ▸ hi)]
    simp
  refine ⟨c,⟨n,c,rfl,fun b v => hk b ?_⟩,g⟩
  exact fun i hi => (g i (hc.symm ▸ hi)).trans (v i (hc.symm ▸ hi)).symm

/-- A positive marker for a natural number together with the negative
markers for all its predecessors. -/
def Mark (u : Set ℕ) (i k : ℕ) :=
  ∀ j ≤ k, Bases.cell i j ∈ Joint.right u ↔ j = k

theorem unique {u i j k} (a : Mark u i j) (b : Mark u i k) : j = k := by
  rcases le_total j k with e|e
  · exact (b j e).mp ((a j le_rfl).mpr rfl)
  exact ((a k e).mp ((b k le_rfl).mpr rfl)).symm

def Test (f : (ℕ → ℕ) → Law.Sample) (n : ℕ) (u : Set ℕ) :=
  ∃ a : ℕ → ℕ, (∀ i < n, Mark u i (a i)) ∧
    ∀ i < n, i ∈ raw (f a) ↔ i ∈ Joint.left u

theorem local_test (f : (ℕ → ℕ) → Law.Sample) (n : ℕ) (u : Set ℕ) (p : Test f n u) :
    ∃ k, ∀ v, (∀ i < k, i ∈ u ↔ i ∈ v) → Test f n v := by
  obtain ⟨a,l,t⟩ := p
  let index (i j : ℕ) := Bases.cell i j + Bases.cell i j + 1
  let width (i : ℕ) := (Finset.range (a i + 1)).sup (index i)
  let b := (Finset.range n).sup width
  refine ⟨max (n+n) (b+1),fun v x => ⟨a,?_,?_⟩⟩
  · intro i hi j hj
    have d : index i j ≤ b :=
      (Finset.le_sup (f := index i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        (Finset.le_sup (f := width) (Finset.mem_range.mpr hi))
    exact (x (index i j) (by omega)).symm.trans (l i hi j hj)
  exact fun i hi => (t i hi).trans (x (i+i) (by omega))

theorem range_code {f : (ℕ → ℕ) → Law.Sample} (c : Continuous f) :
    ∃ r, Projects r (range f) := by
  obtain ⟨r,h⟩ := of_local (local_test f)
  refine ⟨r,fun z => ?_⟩
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨codeGraph a,(h _).mpr fun n => ⟨a,fun i _ j _ => ?_,?_⟩⟩
    · rw [Joint.right_zip,cell_mem,eq_comm]
    rw [Joint.left_zip]
    exact fun _ _ => Iff.rfl
  rintro ⟨b,q⟩
  let u := SeedCode.zip (raw z) b
  have a : ∀ n, Test f n u := (h u).mp q
  choose g hg ag using a
  let w := fun n => g (n+1) n
  have p (n : ℕ) (i : ℕ) (hi : i < n) : g n i = w i :=
    unique (hg n i hi) (hg (i+1) i (Nat.lt_succ_self i))
  let m := Dyadic.sampleHomeo (Dyadic.weave numbers)
  refine ⟨w,m.injective ?_⟩
  ext i
  let y := fun x => m (f x) i
  have cy : Continuous y := (continuous_apply i).comp (m.continuous.comp c)
  obtain ⟨_,⟨x,k,rfl⟩,e,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show w ∈ y ⁻¹' {y w} from rfl) ((isOpen_discrete _).preimage cy)
  rw [← PiNat.mem_cylinder_iff_eq.mp e] at sub
  let n := max k (i+1)
  have d : y (g n) = y w :=
    sub (PiNat.mem_cylinder_iff.mpr fun j hj => p n j (hj.trans_le (le_max_left _ _)))
  have z' := ag n i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
  rw [show Joint.left u = raw z from Joint.left_zip _ _] at z'
  exact d.symm.trans (Bool.eq_iff_iff.mpr z')

end NormalForm

theorem analytic_code {K : Set Law.Sample} (h : AnalyticSet K) : ∃ r, Projects r K := by
  rw [AnalyticSet] at h
  rcases h with rfl|⟨f,c,rfl⟩
  · refine ⟨∅,fun z => ⟨False.elim,?_⟩⟩
    rintro ⟨w,p⟩
    obtain ⟨_,x,_⟩ := p 0
    exact x
  exact NormalForm.range_code c

/-- Positive and negative real codes suffice for the full Borel σ-algebra. -/
theorem borel_codes {K : Set Law.Sample} (h : MeasurableSet K) :
    (∃ r, Projects r K) ∧ (∃ r, Projects r Kᶜ) := by
  have : PolishSpace Law.Sample := by constructor
  exact ⟨analytic_code h.analyticSet,analytic_code h.compl.analyticSet⟩

theorem raw_injective : Function.Injective raw := by
  intro s t eq
  apply (Dyadic.sampleHomeo (Dyadic.weave numbers)).injective
  funext i
  exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp eq i)

theorem Projects.analytic {K : Set Law.Sample} {r : Set ℕ} (p : Projects r K) :
    AnalyticSet K := by
  have : PolishSpace Law.Sample := by constructor
  let m := Dyadic.sampleHomeo (Dyadic.weave numbers)
  let proj (z : Law.Sample) := m.symm (fun i => m z (i+i))
  have c : Continuous proj :=
    m.symm.continuous.comp (continuous_pi fun i => (continuous_apply (i+i)).comp m.continuous)
  have eq (z : Law.Sample) : raw (proj z) = Joint.left (raw z) := by
    ext i
    change m (m.symm (fun j => m z (j+j))) i = true ↔ m z (i+i) = true
    rw [m.apply_symm_apply]
  suffices K = proj '' region r by
    rw [this]
    exact (region_gdelta r).measurableSet.analyticSet.image_of_continuous c
  ext z
  rw [p z]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨w,d⟩ := raw_onto (SeedCode.zip (raw z) a)
    refine ⟨w,show GCode r (raw w) by rwa [d],raw_injective ?_⟩
    rw [eq,d,Joint.left_zip]
  rintro ⟨w,h,rfl⟩
  refine ⟨Joint.right (raw w),?_⟩
  rw [eq,Joint.unzip]
  exact h

theorem coded_iff_borel (K : Set Law.Sample) :
    ((∃ r, Projects r K) ∧ (∃ r, Projects r Kᶜ)) ↔ MeasurableSet K := by
  refine ⟨?_,borel_codes⟩
  rintro ⟨⟨_,a⟩,⟨_,b⟩⟩
  exact a.analytic.measurableSet_of_compl b.analytic

def BorelCode (W : Set V) (K : Set Law.Sample) :=
  PositiveCode W K ∧ PositiveCode W Kᶜ

theorem BorelCode.measurable {W : Set V} {K : Set Law.Sample} (c : BorelCode W K) :
    MeasurableSet K := by
  obtain ⟨⟨r,_,p⟩,⟨s,_,q⟩⟩ := c
  exact (coded_iff_borel K).mp ⟨⟨r,p⟩,⟨s,q⟩⟩

end Idempotent_Ultrafilters.Universe.Sample
