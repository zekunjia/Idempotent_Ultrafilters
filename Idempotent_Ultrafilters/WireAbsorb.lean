module

public import Idempotent_Ultrafilters.WireGeneric
public import Idempotent_Ultrafilters.WireTail
public import Idempotent_Ultrafilters.WirePorts

/-! # Absorbing set forcing into a single large collapse coordinate -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

open Collapse Machine

variable {D : V} {n : ℕ} {f : ℕ → V} {G : Set P}

theorem absorb (S : Site M P) (h : TransitiveZF M) (hx : X ∈ M)
    (u : Ports M X S.carrier) (hg : S.GroundGeneric G) (hn : TransitiveZF (S.ext G))
    (hk : ({X} : V) ∈ M) (hk' : ({X} : V) ∈ S.ext G) {H : Set (Collapse.P {X})}
    (hh : (Collapse.site hn hk').GroundGeneric H) :
    ∃ J, (Collapse.site h hk).GroundGeneric J ∧
      (Collapse.site h hk).ext J = (Collapse.site hn hk').ext H := by
  obtain ⟨p,hp⟩ := hg.1.inhabited
  obtain ⟨L,⟨E⟩⟩ := machines S h hx u hg
  obtain ⟨x,hm,_⟩ := L.onto p p le_rfl
  obtain ⟨f,hf,rfl,_⟩ := read_stream hn hk' ⟨x,hm⟩ hh
  obtain ⟨hy,cof⟩ := E.generic h hx hk hg hp hn (S.includes h hg.1) hk' hf hh
  exact ⟨_,hy,E.recover (fun _ => rfl) h hx hk hg hn rfl hk' hp hf hh hy cof⟩

theorem absorb_tail (S : Site M P) (h : TransitiveZF M) {K : V} (hk : K ∈ M)
    (hx : X ∈ K) (u : Ports M X S.carrier) (hg : S.GroundGeneric G)
    (hn : TransitiveZF N) (eq : S.ext G = N) (hk' : K ∈ N) {H : Set (Collapse.P K)}
    (hh : (Collapse.site hn hk').GroundGeneric H) :
    ∃ J, (Collapse.site h hk).GroundGeneric J ∧
      (Collapse.site h hk).ext J = (Collapse.site hn hk').ext H := by
  subst N
  exact tail_compress S h hk hx u hg hn hk' hh
    (fun h₀ h₁ _ hg' => absorb S h (h.transitive hk hx) u hg hn h₀ h₁ hg')

end Wire

end Idempotent_Ultrafilters.Universe
