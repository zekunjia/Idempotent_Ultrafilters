module

public import Idempotent_Ultrafilters.MathiasFusion
public import Idempotent_Ultrafilters.MathiasHereditary
public import Idempotent_Ultrafilters.GalvinLemma

/-!
# Pure decision for Mathias forcing

Thinning only the reservoir, one may either avoid a given ground set of
conditions below the resulting condition, or make it predense there.
In the predense case the full path of each refinement yields a common
extension with a condition in the ground set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mathias

open ForcingName Set

variable {M : Set V}

theorem pure (h : TransitiveZF M) (hc : DependentChoice M) {D : V} (hd : D ∈ M)
    (p : Condition M) :
    ∃ q ≤ p, q.s = p.s ∧ ((∀ r ≤ q, code r ∉ D) ∨
      ∀ r ≤ q, ∃ u ≤ r, ∃ v : Condition M, code v ∈ D ∧ u ≤ v) := by
  obtain ⟨Z,hz,zp,zi,decide⟩ := fuse h hc hd p (Subset.refl p.s)
  have hf := witness_section h hd hz (Two.finite_real h p.fin)
  obtain ⟨Y,hy,yz,yi,alt⟩ := Galvin.thin h hc hf hz zi
  have yp := yz.trans zp
  let q : Condition M := ⟨p.s,p.fin,Y,hy,yi,fun i e j f => p.lt i e j (yp f)⟩
  have extra (r : Condition M) (hr : r ≤ q) : r.s \ p.s ⊆ Y :=
    fun _ hj => (hr.2.1 hj.1).resolve_left hj.2
  refine ⟨q,⟨Subset.rfl,subset_union_left,yp⟩,rfl,?_⟩
  rcases alt with avoid | accept
  · left
    intro r hr hd'
    have sub := extra r hr
    rcases decide _ r.fin.sdiff (sub.trans yz) with hw | he
    · exact avoid _ r.fin.sdiff sub ⟨Two.finite_real h r.fin.sdiff,hw⟩
    · have eq : p.s ∪ (r.s \ p.s) = r.s := union_sdiff_cancel hr.1
      exact r.inf ((he r hd' eq.symm).subset
        (show r.A ⊆ r.A ∩ Z from fun _ hj => ⟨hj,yz (hr.2.2 hj)⟩))
  · right
    intro r hr
    let E := (r.s \ p.s) ∪ r.A
    have ey : E ⊆ Y := union_subset (extra r hr) hr.2.2
    have ei : E.Infinite := r.inf.mono subset_union_right
    obtain ⟨n,hw⟩ := Galvin.Accept.absolute h hc hf (empty_real h) hy accept ey ei
    rw [empty_union] at hw
    let w : Condition M := ⟨p.s,p.fin,Z,hz,zi,fun i e j f => p.lt i e j (zp f)⟩
    obtain ⟨v,hv,fit⟩ := from_witness (p := w) (Subset.refl p.s) (ey.trans yz) hw.2
    have eq : p.s ∪ E = r.s ∪ r.A := by
      unfold E
      rw [← union_assoc,union_sdiff_cancel (show p.s ⊆ r.s from hr.1)]
    rw [eq] at fit
    have inf : (r.s ∪ r.A).Infinite := r.inf.mono subset_union_right
    obtain ⟨u,hur,huv⟩ := compatible h inf (p := r) (q := v) ⟨subset_union_left,Subset.rfl⟩ fit
    exact ⟨u,hur,v,hv,huv⟩

end Idempotent_Ultrafilters.Universe.Mathias
