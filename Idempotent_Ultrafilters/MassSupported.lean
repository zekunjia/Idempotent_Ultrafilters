module

public import Idempotent_Ultrafilters.MassCylinder

/-!
# Cylinder events on a specified set of coordinates

Pasting two internal assignments on an internal support proves that a
cylinder determined by an arbitrary set of coordinates already depends
on a finite subset of those coordinates.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {J U F A a : V}

def supported (M : Set V) (J U : V) :=
  ZFSet.sep (Depends (internalPower M J) U) (cylinder M J)

theorem mem_supported : A ∈ supported M J U ↔
    A ∈ cylinder M J ∧ Depends (internalPower M J) U A := ZFSet.mem_sep

theorem supported_term (h : TransitiveZF M) {k : ℕ} {j u : Env k → V}
    (hj : Term M j) (hu : Term M u) : Term M fun v => supported M (j v) (u v) :=
  (cylinder_term h hj).comprehend h (fun v => Depends (internalPower M (j v)) (u v))
    (depends_def h (hj.internalPower h).weaken hu.weaken (first M k))

theorem supported_alg (h : TransitiveZF M) (mj : J ∈ M) (mu : U ∈ M) :
    Algebra M (internalPower M J) (supported M J U) where
  space := internalPower_mem h mj
  family := (supported_term h (Term.param mj) (Term.param mu)).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  univ := mem_supported.mpr ⟨(cylinder_alg h mj).univ,fun _ hx _ hy _ => iff_of_true hx hy⟩
  sub _ ha := (cylinder_alg h mj).sub _ (mem_supported.mp ha).1
  diff _ ha _ hb := by
    obtain ⟨ca,da⟩ := mem_supported.mp ha
    obtain ⟨cb,db⟩ := mem_supported.mp hb
    refine mem_supported.mpr ⟨(cylinder_alg h mj).diff _ ca _ cb,?_⟩
    intro x hx y hy eq
    rw [ZFSet.mem_sdiff,ZFSet.mem_sdiff,da x hx y hy eq,db x hx y hy eq]
  join _ ha _ hb := by
    obtain ⟨ca,da⟩ := mem_supported.mp ha
    obtain ⟨cb,db⟩ := mem_supported.mp hb
    refine mem_supported.mpr ⟨(cylinder_alg h mj).join _ ca _ cb,?_⟩
    intro x hx y hy eq
    rw [ZFSet.mem_union,ZFSet.mem_union,da x hx y hy eq,db x hx y hy eq]

theorem supported_mono {U' : V} (s : U ⊆ U') : supported M J U ⊆ supported M J U' :=
  fun _ e => mem_supported.mpr ⟨(mem_supported.mp e).1,(mem_supported.mp e).2.mono s⟩

theorem bit_supported (h : TransitiveZF M) (mj : J ∈ M) (ha : a ∈ J) (hu : a ∈ U) :
    bit M J a ∈ supported M J U := by
  refine mem_supported.mpr ⟨bit_mem h mj ha,?_⟩
  intro x hx y hy eq
  have e : a ∈ x ∩ U ↔ a ∈ y ∩ U := by rw [eq]
  simpa only [mem_bit,and_iff_right hx,and_iff_right hy,ZFSet.mem_inter,and_iff_left hu] using e

/-- Only the first support needs to be internal for the pasting argument. -/
theorem Depends.inter (d : Depends (internalPower M J) F A) (h : TransitiveZF M)
    (mf : F ∈ M) (e : Depends (internalPower M J) U A) :
    Depends (internalPower M J) (F ∩ U) A := by
  intro x hx y hy eq
  obtain ⟨mx,sx⟩ := mem_internalPower.mp hx
  obtain ⟨my,sy⟩ := mem_internalPower.mp hy
  let z := x ∩ F ∪ (y \ F)
  have mz := ((Term.param (internal_inter h mx mf)).join (Term.param (internal_diff h my mf)) h).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  have hz : z ∈ internalPower M J := by
    refine mem_internalPower.mpr ⟨mz,?_⟩
    intro a ha
    rcases ZFSet.mem_union.mp ha with ha|ha
    · exact sx (ZFSet.mem_inter.mp ha).1
    · exact sy (ZFSet.mem_sdiff.mp ha).1
  have left : x ∩ F = z ∩ F := by
    ext a
    simp only [z,ZFSet.mem_inter,ZFSet.mem_union,ZFSet.mem_sdiff]
    tauto
  have right : z ∩ U = y ∩ U := by
    ext a
    have same : a ∈ x ∩ (F ∩ U) ↔ a ∈ y ∩ (F ∩ U) := by rw [eq]
    simp only [z,ZFSet.mem_inter,ZFSet.mem_union,ZFSet.mem_sdiff] at same ⊢
    tauto
  exact (d x hx z hz left).trans (e z hz y hy right)

theorem finite_support (h : TransitiveZF M) (mj : J ∈ M) (ha : A ∈ supported M J U) :
    ∃ F, F ⊆ U ∩ J ∧ FiniteV F ∧ Depends (internalPower M J) F A := by
  obtain ⟨ca,da⟩ := mem_supported.mp ha
  obtain ⟨_,_,F,sf,ff,df⟩ := mem_cylinder.mp ca
  have mf := finiteV_mem h ff fun _ e => h.transitive mj (sf e)
  refine ⟨F ∩ U,?_,ff.subset (fun _ e => (ZFSet.mem_inter.mp e).1),df.inter h mf da⟩
  intro x hx
  obtain ⟨hf,hu⟩ := ZFSet.mem_inter.mp hx
  exact ZFSet.mem_inter.mpr ⟨hu,sf hf⟩

end Idempotent_Ultrafilters.Universe.Mass
