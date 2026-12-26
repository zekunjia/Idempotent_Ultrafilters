module

public import Idempotent_Ultrafilters.UniverseCover

/-!
# Internal least-element choice

An order satisfying the internal least-element test supplies a single
choice graph on all nonempty internal subsets. The graph is obtained by
separation from a bound on the pairs of subsets and elements.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {A L : V}

theorem IndexOrder.picks (hl : IndexOrder M A L) (h : TransitiveZF M)
    (ha : A ∈ M) (hL : L ∈ M) :
    ∃ f ∈ M, Functional f ∧
      ∀ b ∈ M, b ⊆ A → (∃ x, x ∈ b) → applyGraph f b ∈ b := by
  obtain ⟨B,hB,hsub⟩ := h.power A ha
  obtain ⟨T,hT,hpair⟩ := Fusion.bound h hB ha
  have hd : Definable M (fun v : Env 1 => ∃ b ∈ B, ∃ y ∈ b,
      v 0 = ZFSet.pair b y ∧ ∀ z ∈ b, ZFSet.pair y z ∈ L) := by
    apply Tower.bex h (Term.param hB)
    apply Tower.bex h (first M 1)
    let b := (first M 1).weaken
    let y := first M 2
    let t := (first M 0).weaken.weaken
    apply (t.eq (b.pair y h)).and
    apply Tower.ball h b
    exact (Term.param hL).relation y.weaken (first M 3) h
  obtain ⟨f,hf,he⟩ := hd.separate h hT
  have graph (b y : V) : ZFSet.pair b y ∈ f ↔
      b ∈ B ∧ y ∈ b ∧ ∀ z ∈ b, ZFSet.pair y z ∈ L := by
    rw [he]
    constructor
    · rintro ⟨_,c,hc,u,hu,e,hle⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨hc,hu,hle⟩
    · rintro ⟨hb,hy,hle⟩
      exact ⟨hpair b hb y (((hsub b).mp hb).2 hy),b,hb,y,hy,rfl,hle⟩
  have funf : Functional f := by
    intro b x y hx hy
    obtain ⟨hb,hx',h₁⟩ := (graph b x).mp hx
    obtain ⟨_,hy',h₂⟩ := (graph b y).mp hy
    have sub := ((hsub b).mp hb).2
    exact hl.antisymm x (sub hx') y (sub hy') (h₁ y hy') (h₂ x hx')
  refine ⟨f,hf,funf,?_⟩
  intro b hb e hne
  obtain ⟨x,hx,hmin⟩ := hl.least b hb e hne
  rw [funf.apply_eq ((graph b x).mpr ⟨(hsub b).mpr ⟨hb,e⟩,hx,hmin⟩)]
  exact hx

end Idempotent_Ultrafilters.Universe
