module

public import Idempotent_Ultrafilters.CollapseJoin
public import Idempotent_Ultrafilters.Ports

/-!
# Passing from absorption on one collapse row to the entire collapse

Split the distinguished row from all remaining rows. After compressing
the first extension into this row, the remaining generic is unchanged;
joining the two parts gives the required generic over the original ground.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {N : Set V} {I : Type} [Preorder I] {K X : V}

theorem tail_compress (U : Site N I) (hN : TransitiveZF N) (hk : K ∈ N)
    (hx : X ∈ K) (_u : Ports N X U.carrier) {G : Set I} (hu : U.GroundGeneric G)
    (hn : TransitiveZF (U.ext G)) (hd : K ∈ U.ext G) {H : Set (P K)}
    (hh : (site hn hd).GroundGeneric H)
    (ab : ∀ (hk₀ : ({X} : V) ∈ N) (hd₀ : ({X} : V) ∈ U.ext G) {H₀ : Set (P {X})},
      (site hn hd₀).GroundGeneric H₀ →
        ∃ J, (site hN hk₀).GroundGeneric J ∧ (site hN hk₀).ext J = (site hn hd₀).ext H₀) :
    ∃ J, (site hN hk).GroundGeneric J ∧ (site hN hk).ext J = (site hn hd).ext H := by
  have sub := U.includes hN hu.1
  have hX := hN.transitive hk hx
  have hk₀ : ({X} : V) ∈ N := by simpa using hN.pairing _ hX _ hX
  have hd₀ := sub hk₀
  have incl : ({X} : V) ⊆ K := by
    intro y hy
    rwa [ZFSet.mem_singleton.mp hy]
  obtain ⟨b,hb,eu,dis⟩ := complement hN hk hk₀ incl
  have ht := trace_generic hn hd hd₀ incl hh
  have hm := (site hn hd₀).generic_extension hn ht
  have hb' := (site hn hd₀).includes hn ht.1 (sub hb)
  have tail := tail_generic hn hd hd₀ (sub hb) eu dis hh hm hb'
  have ext := tail_ext hn hd hd₀ (sub hb) eu dis hh hm hb'
  obtain ⟨J,hj,ej⟩ := ab hk₀ hd₀ ht
  obtain ⟨L,hl,el⟩ := join_over hN hk hk₀ hb eu dis hj hm ej hb' tail
  exact ⟨L,hl,el.trans ext.symm⟩

end Idempotent_Ultrafilters.Universe.Collapse
