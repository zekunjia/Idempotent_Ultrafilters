module

public import Idempotent_Ultrafilters.RawSound
public import Idempotent_Ultrafilters.RawCert

/-! # Enlargement of local comparisons -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem map_step {p x y : V} {R T : V → V → V → Prop}
    (hs : S.step R p x y)
    (hf : ∀ r ∈ S.carrier, ∀ a b u v, ZFSet.pair a u ∈ x → ZFSet.pair b v ∈ y →
      R r u v → T r u v) : S.step T p x y := by
  constructor
  · intro a ha u hu e q hq hp hqa
    obtain ⟨r,hr,hrq,b,hb,hrb,v,hv,f,hR⟩ := hs.1 a ha u hu e q hq hp hqa
    exact ⟨r,hr,hrq,b,hb,hrb,v,hv,f,hf _ hr a b u v e f hR⟩
  · intro b hb v hv f q hq hp hqb
    obtain ⟨r,hr,hrq,a,ha,hra,u,hu,e,hR⟩ := hs.2 b hb v hv f q hq hp hqb
    exact ⟨r,hr,hrq,a,ha,hra,u,hu,e,hf _ hr a b u v e f hR⟩

theorem step_of_certified {p x y : V} (hp : p ∈ S.carrier)
    (hx : x ∈ M) (hy : y ∈ M) (hc : S.certified p x y) :
    S.step S.certified p x y := by
  obtain ⟨t,ht,hc,he⟩ := hc
  exact S.map_step (hc p hp x hx y hy he)
    (fun _ _ _ _ _ _ _ _ hh => ⟨_,ht,hc,hh⟩)
