module

public import Idempotent_Ultrafilters.RamseyReadout
public import Idempotent_Ultrafilters.RamseyAlternative
public import Idempotent_Ultrafilters.RamseyGeneric
public import Idempotent_Ultrafilters.RamseyClash

/-! # Finite-to-one recovery in each generic extension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

theorem ramsey_contact (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hr : RamseyDomain M) (hu : UniformDomain M) {x : V} (hx : x ∈ M)
    (A : Set ℕ) (ha : A ∈ reals M) (hi : A.Infinite)
    (hf : ∀ G, Generic G → A ∈ genericFamily G → Mixed.FreeOn (reals M) (readFamily h x G)) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ Contacts h x B := by
  by_contra hn
  obtain ⟨R,hR,he⟩ := bad_set h hm hx
  have next (D) (hd : D ∈ reals M) (da : D ⊆ A) (di : D.Infinite) :
      ∃ B ∈ reals M, ZFSet.pair (real D) (real B) ∈ R := by
    rcases reject_or_contact h hx hd (fun G hg hD =>
      hf G hg ((hg.base h).upward hD ha da)) with ht|⟨B,hb,hb'⟩
    · exact (hn ⟨D,hd,da,di,ht⟩).elim
    · exact ⟨B,hb,(he D hd B hb).mpr hb'⟩
  obtain ⟨Y,hy,ya,yi,g,hg,hfun,hw⟩ := hu A ha hi R hR next
  obtain ⟨Z,hz,zy,zi,zr⟩ := Ramp.prepare h hc hr hg hfun hy yi
  apply no_bad_table h hm hc hz zi (fun G hG hZ =>
    hf G hG ((hG.base h).upward hZ ha (zy.trans ya))) (Ramp.tab_mem h hg hfun hz)
  intro D hd dz di
  obtain ⟨B,hb,hg',hb'⟩ := hw D hd (dz.trans zy) di
  have bad := (he _ hd _ hb).mp hb'
  rw [zr.read h hfun hd dz di hg' bad.1]
  exact ⟨hb,bad⟩

theorem ramsey_recovery (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hr : RamseyDomain M) (hu : UniformDomain M) {G : Set (Reservoir M)} (hg : Generic G) :
    RecoversAll h G :=
  dense_recovers h hm hc (fun _ hx =>
    dense_of_contact h hc hx (ramsey_contact h hm hc hr hu hx)) hg

end Idempotent_Ultrafilters.Universe
