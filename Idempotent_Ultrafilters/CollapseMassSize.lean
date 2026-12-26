module

public import Idempotent_Ultrafilters.MassHeredCoords
public import Idempotent_Ultrafilters.MassStreamsSmall
public import Idempotent_Ultrafilters.UniverseHeredCode
public import Idempotent_Ultrafilters.MassDecode
public import Idempotent_Ultrafilters.MassActive
public import Idempotent_Ultrafilters.MassSite

/-!
# Size of the positive-event forcing in the full collapse

Each event in the active algebra has a hereditarily countable code.
The outer extension enumerates all these codes, and can then enumerate
all the internal approximation sequences, including the positive ones.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N D : Set V} {H B : V}

namespace Collapse

variable {K : V} {G : Set (P K)}

theorem small_hered (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (her : ∀ t ∈ H, HeredSmall N t) :
    SmallSet ((site h e.height).ext G) H := by
  have d := e.core
  have omega : Term D (fun _ : Env 0 => ZFSet.omega) := Term.param d.infinity
  have index := (omega.product omega d).closed Fin.elim0 (fun i => Fin.elim0 i)
  have small := small_power e h hc hg m index
  obtain ⟨f,hf,onto⟩ := hered_codes m.zf
  obtain ⟨g,mg,func,graph⟩ := hf.graph m.zf (internalPower_mem m.zf (m.base (e.part index)))
  apply small.of_cover ((site h e.height).generic_extension h hg) (m.sub hg mg) func
  intro x hx
  obtain ⟨r,hr,rfl⟩ := (onto x).mp (her x hx)
  exact ⟨r,hr,graph r hr⟩

theorem mass_size (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (m : Intermediate e h G N) (cn : InternalChoice N) (mh : H ∈ N)
    (her : ∀ t, t ∈ H ↔ HeredSmall N t) (sub : B ⊆ H)
    (d : Mass.Space N) (eq : d.C = Mass.active N H B) :
    SmallSet ((site h e.height).ext G) B ∧ SmallSet ((site h e.height).ext G) d.site.carrier := by
  have small := small_hered e h hc hg m (H := H) (fun t => (her t).mp)
  have mj := Mass.coords_mem m.zf mh
  have map : Endomap N (Mass.decode N (Mass.coords N H)) :=
    fun c => Mass.decode_term m.zf (Term.param mj) c
  obtain ⟨g,mg,func,graph⟩ := map.graph m.zf mh
  have sc : SmallSet ((site h e.height).ext G) d.C := by
    apply small.of_cover ((site h e.height).generic_extension h hg) (m.sub hg mg) func
    intro A ha
    rw [eq] at ha
    have coords := Mass.hered_coords m.zf cn (H := H) (fun t => (her t).mp)
    obtain ⟨c,hc,rfl⟩ := Mass.cylinder_code m.zf cn mj coords (Mass.mem_supported.mp ha).1
    exact ⟨c,(her c).mpr hc,graph c ((her c).mpr hc)⟩
  refine ⟨small.subset sub,small_streams e h hc hg m cn d.alg.family sc ?_⟩
  intro s hs
  obtain ⟨p,rfl⟩ := (d.site.elements s).mp hs
  exact ⟨(d.unpack p).mem,(d.unpack p).stream.1,(d.unpack p).stream.2.1⟩

end Collapse

end Idempotent_Ultrafilters.Universe
