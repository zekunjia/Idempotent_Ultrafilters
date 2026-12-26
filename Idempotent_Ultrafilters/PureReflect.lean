module

public import Idempotent_Ultrafilters.PureRead
public import Idempotent_Ultrafilters.PureTraceName

/-! # Selective branch reflection for arbitrary ground labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Pure

open Set

variable {w F : Mixed.Family} {D : V} {s A : Set ℕ}

/-- Every externally witnessed path labelled by a pseudo-intersection
can be replaced by an internal path labelled by a large set. -/
theorem reflect_trace (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) {W L C bits : V}
    (hW : W ∈ M) (hl : L ∈ M) (hC : C ∈ M) (hb : bits ∈ M)
    {X : Set ℕ} (hx : Pseudo w X) (he : ∃ f, Traces W L C bits X f) :
    ∃ A ∈ w, ∃ f, omegaGraph f ∈ M ∧ Traces W L C bits A f := by
  obtain ⟨u,hu,p,hp,force⟩ := trace_name h hc hw hs hW hl hC hb hx he
  obtain ⟨g,hg,htr⟩ := force X hx hp
  obtain ⟨A,ha,_,f,hf,read⟩ := read_decisions h hc hw hs hW hu hx hp hg (fun n => (htr n).1)
  refine ⟨A,ha,f,hf,fun n => ?_⟩
  obtain ⟨q,hq,qp,d⟩ := read n
  obtain ⟨r,hr,_,e⟩ := read (n+1)
  have step (i : ℕ) :
      (ZFSet.pair (f n) (nat i) ∈ C → (i ∈ A ↔ ZFSet.pair (f n) (nat i) ∈ bits)) ∧
      ZFSet.pair (f n) (f (n+1)) ∈ L := by
    obtain ⟨Y,hy,qy,ry,eq⟩ := realize_digits h hs.1 hx (large_infinite h hs.1 ha) hq hr i
    have gen := generic h hc hw hs hy
    obtain ⟨a,ea,ta⟩ := force Y hy (gen.1.upward qy qp)
    have e₀ := ((site h hw).sequence_truth h hu hW gen ea n d.1).mpr ⟨q,qy,d⟩
    have e₁ := ((site h hw).sequence_truth h hu hW gen ea (n+1) e.1).mpr ⟨r,ry,e⟩
    rw [← e₀, ← e₁]
    exact ⟨fun b => eq.trans ((ta n).2.1 i b),(ta n).2.2⟩
  exact ⟨d.1,fun i => (step i).1,(step 0).2⟩

theorem reflect_below (h : TransitiveZF M) (hc : InternalChoice M)
    (hw : family w ∈ M) (hs : SelectiveOn M w) {W L C bits : V}
    (hW : W ∈ M) (hl : L ∈ M) (hC : C ∈ M) (hb : bits ∈ M)
    {X Y : Set ℕ} (hx : Pseudo w X) (sub : Y ⊆ X) (hi : Y.Infinite)
    (he : ∃ f, Traces W L C bits Y f) :
    ∃ A ∈ w, ∃ f, omegaGraph f ∈ M ∧ Traces W L C bits A f :=
  reflect_trace h hc hw hs hW hl hC hb
    ⟨hi,fun B hB => (hx.2 B hB).subset (sdiff_subset_sdiff_left sub)⟩ he

end Pure

end Idempotent_Ultrafilters.Universe
