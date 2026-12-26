module

public import Idempotent_Ultrafilters.PureSite
public import Idempotent_Ultrafilters.MathiasTruth

/-!
# Path names for restricted Mathias forcing

Restriction of reservoirs preserves the interpretation of any raw name
on the image of a filter. In particular the usual path name still reads
off all the finite stems. Ground-coded forcing tests then recover truth
about the path with ground parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Pure

open ForcingName

variable {M : Set V} {w : Mixed.Family}

theorem value_eq (h : TransitiveZF M) (hw : family w ∈ M) (G : Set (Cond M w)) (x : V) :
    (site h hw).value G x = (Mathias.site h).value (Subtype.val '' G) x := by
  induction x using Site.wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    rw [Site.mem_value,Site.mem_value]
    constructor
    · rintro ⟨p,hp,y,hy,rfl⟩
      exact ⟨_,Set.mem_image_of_mem Subtype.val hp,y,hy,
        (ih y (Site.child_lt (Site.child hy))).symm⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,y,hy,rfl⟩
      exact ⟨q,hq,y,hy,ih y (Site.child_lt (Site.child hy))⟩

theorem through_path (h : TransitiveZF M) (hf : Mixed.FreeOn (reals M) w) (X : Set ℕ) :
    Mathias.path (Subtype.val '' through M w X) = X := by
  ext i
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,hi⟩
    exact hp.1 hi
  · intro hi
    obtain ⟨p,hp,e⟩ := through_stem h hf X i
    refine ⟨_,Set.mem_image_of_mem Subtype.val hp,?_⟩
    rw [e]
    exact ⟨hi,le_refl i⟩

theorem path_name (h : TransitiveZF M) (hw : family w ∈ M)
    (hf : Mixed.FreeOn (reals M) w) :
    ∃ u ∈ M, ∀ X : Set ℕ, X.Infinite → (site h hw).value (through M w X) u = real X := by
  obtain ⟨u,hu,eu⟩ := Mathias.path_name h
  refine ⟨u,hu,?_⟩
  intro X hi
  have hg := (through_filter h hf hi).inhabited.image Subtype.val
  rw [value_eq,eu _ hg,through_path h hf]

theorem path_truth (h : TransitiveZF M) (hw : family w ∈ M)
    (hf : Mixed.FreeOn (reals M) w) {K x : V} (hk : K ∈ M) (hx : x ∈ M) (φ : Formula 3) :
    ∃ D ∈ M, ∀ X : Set ℕ, X.Infinite → (site h hw).GroundGeneric (through M w X) →
      (φ.sat ((site h hw).ext (through M w X)) (Fin.cons (real X) (args K x)) ↔
       ∃ p ∈ through M w X, (site h hw).code p ∈ D) := by
  let S := site h hw
  obtain ⟨u,hu,eu⟩ := path_name h hw hf
  let a : Env 3 := Fin.cons u (fun i : Fin 2 => S.standard (args K x i))
  have ha : ∀ i, a i ∈ M := Definable.cons_mem hu
    (fun i => S.standard_mem h (Definable.cons_mem (v := fun _ : Fin 1 => K) hx (fun _ => hk) i))
  have defn := S.evaluate_def h φ (a := fun _ : Env 1 => a) (first M 0)
    (fun i => Term.param (ha i))
  obtain ⟨D,hd,ed⟩ := defn.separate h S.inside
  refine ⟨D,hd,?_⟩
  intro X hi hg
  have eq : (fun i => S.value (through M w X) (a i)) = Fin.cons (real X) (args K x) := by
    funext i
    cases i using Fin.cases with
    | zero => exact eu X hi
    | succ i => simp only [a,Fin.cons_succ,S.standard_value hg.1.inhabited]
  rw [← eq,S.truth h hg φ ha]
  exact exists_congr fun p => and_congr_right fun _ =>
    ((ed _).trans (and_iff_right (S.point p))).symm

end Idempotent_Ultrafilters.Universe.Pure
