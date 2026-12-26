module

public import Idempotent_Ultrafilters.RelAnalyticLimit

/-!
# Computability of internal analytic ultrafilter reductions

Projecting an internally definable closed relation with a selective
support parameter yields a computed family whenever the resulting
family is an internal ultrafilter. Neither the relation nor its
individual sections are assumed to be monotone.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set Analytic

variable {M : Set V} {p r : Mixed.Family}

theorem of_analytic (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hr : IsUF M r)
    {P : Analytic.Predicate} (hd : Analytic.Internal M P) (hcl : Analytic.PrefixClosed M P)
    (e : ∀ X ∈ reals M, X ∈ r ↔ ∃ Y ∈ p, ∃ z : ℕ → ℕ, MapCode M z ∧ P X Y z) :
    Computed M p r := by
  obtain ⟨c,wc,ec⟩ := Analytic.code h hd
  apply of_cube h hc hp wp hr wc
  intro X hx
  constructor
  · intro hu
    obtain ⟨Y,hy,z,hz,he⟩ := (e X hx).mp hu
    obtain ⟨K,hk,hb⟩ := Analytic.thin h hp hz
    refine ⟨K ∩ Y,hp.1.inter hk hy,?_⟩
    intro s t fs ft hst hs ht
    apply (ec s (Two.finite_real h fs) t (Two.finite_real h ft)).mp hst
    refine ⟨X,hx,Y,hp.1.subset hy,codeGraph z,numeric_real h hz,hs,
      ht.trans inter_subset_right,(code_iff t z).mpr ?_,z,rfl,he⟩
    exact fun i hi j hj => hb i (ht hi).1 j (ht hj).1
  · rintro ⟨H,hh,hh'⟩
    have pass (n : ℕ) : Compatible M P (Xᶜ ∩ Iio n) (H ∩ Iio n) := by
      have fs : (Xᶜ ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
      have ft : (H ∩ Iio n).Finite := (finite_Iio n).subset inter_subset_right
      by_contra hn
      exact hh' _ _ fs ft ((ec _ (Two.finite_real h fs) _ (Two.finite_real h ft)).mpr hn)
        inter_subset_left inter_subset_left
    obtain ⟨A,ha,hsub,he⟩ := Analytic.extract h (hc.dependentChoice h) hp.1 wp hd hcl hx hh pass
    exact hr.upward ((e A ha).mpr he) hx hsub

end Idempotent_Ultrafilters.Universe.Rel
