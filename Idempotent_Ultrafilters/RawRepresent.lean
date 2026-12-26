module

public import Idempotent_Ultrafilters.RawOpenQuant

/-!
# Representing open predicates by a single name

Each witness for a real labels a copy of its constant name. The resulting
ground set of pairs works simultaneously for all generic filters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem represent (h : TransitiveZF M) {Q : Set ℕ → Set (Reservoir M) → Prop}
    (hq : OpenTest M (fun v : Env 1 => Q (asReal (v 0)))) :
    ∃ x ∈ M, ∀ G, Generic G →
      (reservoirSite h).value G x = family {A ∈ reals M | Q A G} := by
  obtain ⟨F,hd,hf⟩ := hq
  let S := reservoirSite h
  let U := family (reals M)
  have hu : U ∈ M := reals_mem h
  obtain ⟨B,hb,eb⟩ := (S.standard_term h (first M 0)).image h hu
  let R (c b : V) := ∃ a ∈ U, F (fun _ => a) c ∧ S.standard a = b
  have hr : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply Tower.bex h (Term.param hu)
    exact (hd.reindex (Fin.cons (1 : Fin 3) (fun _ : Fin 1 => 0))).and
      ((S.standard_term h (first M 2)).eq (Term.var M (2 : Fin 3)))
  obtain ⟨x,hx,ex⟩ := relation_set h S.inside hb (R := R) hr
  refine ⟨x,hx,?_⟩
  intro G hg
  have test (A : Set ℕ) (ha : A ∈ reals M) :
      Q A G ↔ ∃ p ∈ G, F (fun _ => real A) (S.code p) := by
    have he := hf (fun _ => real A) (fun _ => mem_reals.mp ha) G hg
    simp only [asReal_real] at he
    exact he
  apply ZFSet.ext
  intro z
  rw [Site.mem_value,mem_family_iff]
  constructor
  · rintro ⟨p,hp,y,hy,rfl⟩
    obtain ⟨c,_,b,_,⟨a,ha,hc,rfl⟩,e⟩ := (ex _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨A,hA,rfl⟩ := mem_family_iff.mp ha
    exact ⟨A,⟨hA,(test A hA).mpr ⟨p,hp,hc⟩⟩,(S.standard_value hg.1.inhabited _).symm⟩
  · rintro ⟨A,⟨ha,hq⟩,rfl⟩
    obtain ⟨p,hp,hc⟩ := (test A ha).mp hq
    have hm : real A ∈ U := mem_family.mpr ha
    have hs := (eb (S.standard (real A))).mpr ⟨_,hm,rfl⟩
    exact ⟨p,hp,_,(ex _).mpr ⟨_,S.point p,_,hs,⟨_,hm,hc,rfl⟩,rfl⟩,
      S.standard_value hg.1.inhabited _⟩

end Idempotent_Ultrafilters.Universe
