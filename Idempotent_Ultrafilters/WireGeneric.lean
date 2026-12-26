module

public import Idempotent_Ultrafilters.WirePull
public import Idempotent_Ultrafilters.WireRecover

/-! # The encoded stream is generic and its states are cofinal -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

open Collapse Machine

variable {D : V} {n : ℕ} {f : ℕ → V} {G : Set P}

namespace Encoder

variable {T : Site N P} {L : Selector S X} (E : Encoder S X T G L) {p q : P}

theorem receive (h : TransitiveZF M) (hx : X ∈ M) (hk : ({X} : V) ∈ M)
    (hg : S.GroundGeneric G) (hp : p ∈ G) (hq : q ∈ G)
    (hn : TransitiveZF N) (sub : M ⊆ N) (hk' : ({X} : V) ∈ N)
    (hf : ∀ i, f i ∈ X) (hf' : (Collapse.site hn hk').GroundGeneric (stream X f))
    (hD : D ∈ M) (hd : Dense {b : Collapse.P {X} | raw b ∈ D}) :
    (∃ n, E.state p f n ≤ q) ∧ ∃ d ∈ stream X (E.output p f), raw d ∈ D := by
  let R := Collapse.site hn hk'
  obtain ⟨B,hB,eq⟩ :=
    (E.request_def hn (sub hx) R.inside (sub hD) p q).separate hn R.inside
  have de : Dense {a | R.code a ∈ B} := by
    intro a
    obtain ⟨b,hb,e⟩ := E.request_dense h hx hk hg hp hq hn hk' hD hd a
    exact ⟨b,(eq _).mpr ⟨R.point b,hb⟩,e⟩
  obtain ⟨b,hb,be⟩ := hf'.2 B hB de
  obtain ⟨m,c,hc,r,_,rq,sh,run,hit⟩ := ((eq _).mp be).2
  obtain ⟨c,rfl⟩ := (R.elements c).mp hc
  obtain ⟨rfl,_,cl⟩ := E.read p hf hb (c := c) run
  obtain ⟨d,hd,cd⟩ := (hit_iff hn hk' c).mp hit
  have out := E.output_mem p hf
  exact ⟨⟨m,(T.law _ _).mp rq⟩,
    d,(stream_filter out).upward (block_mem_stream out m) ((short_le out sh cl).trans cd),hd⟩

theorem generic (h : TransitiveZF M) (hx : X ∈ M) (hk : ({X} : V) ∈ M)
    (hg : S.GroundGeneric G) (hp : p ∈ G)
    (hn : TransitiveZF N) (sub : M ⊆ N) (hk' : ({X} : V) ∈ N)
    (hf : ∀ i, f i ∈ X) (hf' : (Collapse.site hn hk').GroundGeneric (stream X f)) :
    (Collapse.site h hk).GroundGeneric (stream X (E.output p f)) ∧
      ∀ q ∈ G, ∃ n, E.state p f n ≤ q := by
  refine ⟨⟨stream_filter (E.output_mem p hf),fun _ hd den =>
    (E.receive h hx hk hg hp hp hn sub hk' hf hf' hd den).2⟩,?_⟩
  intro q hq
  let R := Collapse.site h hk
  exact (E.receive h hx hk hg hp hq hn sub hk' hf hf' R.inside
    (fun a => ⟨a,R.point a,le_rfl⟩)).1

end Encoder

end Wire

end Idempotent_Ultrafilters.Universe
