module

public import Idempotent_Ultrafilters.LawSingleProfile
public import Idempotent_Ultrafilters.MassCircuitCoupling

/-! # A sample law from a listing complete modulo null events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory Filter Words

set_option synthInstance.maxSize 512

variable {N W : Set V} {v : Mixed.Family} {R X : Set ℕ}
variable (d : System N W v R)

/-- A row-wise criterion: only the real-valued rows must agree. We do
not require equal labels, equal answers, or even equality of the codes
of the events for individual digits. -/
def Complete (s : ℕ → Member d.B) :=
  ∀ a : Member d.B, ∃ i, ∀ m,
    Below d.w (row N (coords N d.H) a.val m) (row N (coords N d.H) (s i).val m) ∧
    Below d.w (row N (coords N d.H) (s i).val m) (row N (coords N d.H) a.val m)

variable {d} {s : ℕ → Member d.B} {c : Word ↪ ℕ} {T : Law.Tests}

theorem Complete.of_surjective (e : Function.Surjective s) : d.Complete s := by
  intro a
  obtain ⟨i,rfl⟩ := e a
  exact ⟨i,fun _ => ⟨Below.refl d.model d.charge _,Below.refl d.model d.charge _⟩⟩

theorem Complete.data_range (f : d.Complete s) (hm : N.Countable) :
    ∀ᵐ y ∂d.law.toMeasure, range (d.data y ∘ s) = range (d.data y) := by
  let : Countable (Member d.B) := countable_member d.model hm d.labels_mem
  have reps (a : Member d.B) :
      ∀ᵐ y ∂d.law.toMeasure, ∃ i, d.data y a = d.data y (s i) := by
    obtain ⟨i,e⟩ := f a
    have bits (m : ℕ) : ∀ᵐ y ∂d.law.toMeasure, m ∈ d.data y a ↔ m ∈ d.data y (s i) := by
      have u := (Visible.row d a m).meaning
      have z := (Visible.row d (s i) m).meaning
      exact eventuallySubset_antisymm_iff.mpr
        ⟨u.below z (e m).1,z.below u (e m).2⟩
    filter_upwards [ae_all_iff.mpr bits] with y hy
    exact ⟨i,Set.ext hy⟩
  filter_upwards [ae_all_iff.mpr reps] with y hy
  apply Subset.antisymm (range_comp_subset_range _ _)
  rintro _ ⟨a,rfl⟩
  obtain ⟨i,e⟩ := hy a
  exact ⟨i,e.symm⟩

/-- The same ultrafilter works for every realizer. The real containing
the seed digits decodes the mask under the chosen coordinate injection. -/
def Single (d : System N W v R) (s : ℕ → Member d.B) (c : Word ↪ ℕ) (T : Law.Tests)
    (X : Set ℕ) (z : Law.Sample) : Prop :=
  (∃ Y ⊆ X, Law.Realizes T z Y) ∧
    ∃ G, d.stage.site.GroundGeneric G ∧
      (∀ i m, T i z m = true ↔ d.stage.Hit G (row N (coords N d.H) (s i).val m)) ∧
      (∃ Z ∈ reals (d.stage.site.ext G), c ⁻¹' Z = support z.1) ∧
      range (Law.testSet T z) = reals (d.stage.site.ext G) ∧
      family (answerFamily T z) ∈ d.stage.site.ext G ∧
      Mixed.FreeOn (reals (d.stage.site.ext G)) (answerFamily T z) ∧
      (∀ i, Law.testSet T z i ∈ answerFamily T z ↔ z.2 i = true) ∧
      (∀ i j, s i = s j → z.2 i = z.2 j) ∧
      ∀ Y, Law.Realizes T z Y → Pseudo (answerFamily T z) Y

theorem Complete.single (f : d.Complete s) (hm : N.Countable)
    (hx : X ∈ v) (e : Interprets d.law c s T) :
    ∀ᵐ y ∂d.law.toMeasure, d.Single s c T X (sample c s y) := by
  have ground := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    (Visible.row d (s i) j).meaning.hits hm
  filter_upwards [d.profile hm hx,f.data_range hm,e,ground] with y hy eq ey hy0
  obtain ⟨p,Y,sub,inf,ag⟩ := hy
  let z := sample c s y
  have realizer : Law.Realizes T z Y := by
    refine ⟨inf,fun i => ?_⟩
    obtain ⟨b,hb⟩ := ag (s i)
    exact ⟨b,fun m my bm => (ey i m).trans (hb _ my bm)⟩
  have rows : Law.testSet T z = d.data y ∘ s :=
    funext fun i => Set.ext fun m => iff_of_eq (congrArg (· = true) (ey i m))
  have cov : range (Law.testSet T z) = reals (d.stage.site.ext (d.filter y)) :=
    (congrArg range rows).trans (eq.trans p.cover)
  have same : answerFamily T z = d.affirmative y := by
    ext A
    constructor
    · rintro ⟨i,rfl,h⟩
      rw [rows]
      exact (p.answer (s i)).mpr h
    intro h
    obtain ⟨i,rfl⟩ := cov.symm.subset (p.free.subset h)
    apply (answerFamily.answer realizer i).mpr
    rw [rows] at h
    exact (p.answer (s i)).mp h
  exact ⟨⟨Y,sub,realizer⟩,d.filter y,p.gen,
    fun i j => (iff_of_eq (congrArg (· = true) (ey i j))).trans (hy0 i j),⟨_,p.seed,rfl⟩,cov,
    same.symm ▸ p.internal,same.symm ▸ p.free,answerFamily.answer realizer,
    fun _ _ q => congrArg (fun u => y (.inr (u,none))) q,fun _ t => answerFamily.pseudo t⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
