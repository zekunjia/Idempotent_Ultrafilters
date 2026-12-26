module

public import Idempotent_Ultrafilters.WireInternal
public import Idempotent_Ultrafilters.WireLift
public import Idempotent_Ultrafilters.CollapseStream

/-!
# Recovering both forcing extensions from an encoded stream

The selector replays the state sequence on the output alone. When
these states are cofinal in the intermediate filter, its labels are
recoverable using the ground comparison graph. This makes the encoder
tables available for inversion.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Wire.Encoder

open ForcingName Collapse

variable {M N : Set V} {P : Type} [Preorder P] {S : Site M P} {T : Site N P}
  {G : Set P} {X : V} {L : Selector S X}

private theorem cofinal_labels (h : TransitiveZF M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (hg : IsFilter G) {s : ℕ → P} (hs : ∀ i, s i ∈ G)
    (cof : ∀ q ∈ G, ∃ n, s n ≤ q)
    (seq : omegaGraph (fun i => S.code (s i)) ∈ N) : S.labels G ∈ N := by
  obtain ⟨R,hr,er⟩ := S.order_graph h
  have test : Definable N (fun v : Env 1 => ∃ i, ZFSet.pair (S.code (s i)) (v 0) ∈ R) := by
    apply exNat hn
    have a := Diagonal.term hn seq ((first N 1).num hn)
    exact (Term.param (sub hr)).relation a (first N 0).weaken hn
  obtain ⟨A,ha,ea⟩ := test.separate hn (sub S.inside)
  have eq : A = S.labels G := by
    ext z
    rw [ea,Site.labels,ZFSet.mem_range]
    constructor
    · rintro ⟨hz,i,hi⟩
      obtain ⟨q,rfl⟩ := (S.elements _).mp hz
      exact ⟨⟨q,hg.upward (hs i) ((er _ _).mp hi)⟩,rfl⟩
    · rintro ⟨⟨q,hq⟩,rfl⟩
      obtain ⟨i,hi⟩ := cof q hq
      exact ⟨S.point q,i,(er _ _).mpr hi⟩
  exact eq ▸ ha

theorem recover (E : Encoder S X T G L) (codes : ∀ p, T.code p = S.code p)
    (h : TransitiveZF M) (hx : X ∈ M) (hk : ({X} : V) ∈ M)
    (hg : S.GroundGeneric G) (hn : TransitiveZF N) (eq : S.ext G = N)
    (hk' : ({X} : V) ∈ N) {p : P} (hp : p ∈ G) {f : ℕ → V}
    (hf : ∀ i, f i ∈ X) (hf' : (site hn hk').GroundGeneric (stream X f))
    (hy : (site h hk).GroundGeneric (stream X (E.output p f)))
    (cof : ∀ q ∈ G, ∃ n, E.state p f n ≤ q) :
    (site h hk).ext (stream X (E.output p f)) = (site hn hk').ext (stream X f) := by
  have sub : M ⊆ N := eq ▸ S.includes h hg.1
  have hx' := sub hx
  apply Set.Subset.antisymm
  · have hz := (site hn hk').generic_extension hn hf'
    have nz := (site hn hk').includes hn hf'.1
    have graph := stream_graph hn hk' hf hf'
    have out := (E.internal hn hx' hz nz p hf graph).2
    exact stream_ext h hk hz (sub.trans nz) out
  · let W := (site h hk).ext (stream X (E.output p f))
    have hw : TransitiveZF W := (site h hk).generic_extension h hy
    have mw : M ⊆ W := (site h hk).includes h hy.1
    have hy' := E.output_mem p hf
    have out := stream_graph h hk hy' hy
    have seq := (L.internal h hx hw mw p hy' out).1
    have hs : omegaGraph (fun i => S.code (E.state p f i)) ∈ W := by
      simpa only [E.state_eq] using seq
    have labels := cofinal_labels h hw mw hg.1 (E.state_mem hp hf) cof hs
    have nw : N ⊆ W := eq ▸ S.minimal h hw mw labels
    have ht : omegaGraph (fun i => T.code (E.state p f i)) ∈ W := by
      simpa only [codes] using hs
    have graph := E.inverse hn hx' hw nw p hf out ht E.inj
    exact stream_ext hn hk' hw nw graph

end Idempotent_Ultrafilters.Universe.Wire.Encoder
