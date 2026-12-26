module

public import Idempotent_Ultrafilters.UniverseTransitive

/-! # Total coordinate projections for ordered pairs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

namespace PairProjection

def coordinate (b : Bool) (x y : V) : V := if b then y else x

open scoped Classical in
noncomputable def part (b : Bool) (p : V) : V :=
  if e : ∃ a : V × V, ZFSet.pair a.1 a.2 = p then
    coordinate b e.choose.1 e.choose.2
  else ∅

private theorem part_pair (b : Bool) (x y : V) :
    part b (ZFSet.pair x y) = coordinate b x y := by
  have e : ∃ a : V × V, ZFSet.pair a.1 a.2 = ZFSet.pair x y := ⟨(x,y),rfl⟩
  rw [part,dite_eq_left e]
  obtain ⟨a,c⟩ := ZFSet.pair_inj.mp e.choose_spec
  rw [a,c]

end PairProjection

open PairProjection

noncomputable def leftPart : V → V := part false
noncomputable def rightPart : V → V := part true

@[simp] theorem leftPart_pair (x y : V) : leftPart (ZFSet.pair x y) = x :=
  part_pair false x y

@[simp] theorem rightPart_pair (x y : V) : rightPart (ZFSet.pair x y) = y :=
  part_pair true x y

variable {M : Set V} {k : ℕ} {x : Env k → V}

private theorem part_term (hx : Term M x) (h : TransitiveZF M) (b : Bool) :
    Term M fun v => part b (x v) := by
  have inside (p q : V) (e : ZFSet.pair p q ∈ M) : p ∈ M ∧ q ∈ M :=
    descend_pair h (h.pairing _ e _ e) (ZFSet.mem_pair.mpr (Or.inl rfl))
  apply Term.of_graph
  · intro v hv
    unfold part
    split
    · rename_i e
      have t := inside e.choose.1 e.choose.2 (e.choose_spec.symm ▸ hx.closed v hv)
      cases b
      · exact t.1
      · exact t.2
    · exact h.empty
  have top := first M k
  have pair := ((first M (k+1)).weaken.pair (first M (k+2)) h).eq hx.weaken.weaken.weaken
  have co : Term M (fun v : Env (k+3) => coordinate b (drop v 0) (v 0)) := by
    cases b
    · exact (first M (k+1)).weaken
    · exact first M (k+2)
  have test := ((pair.and (top.weaken.weaken.eq co)).ex.ex).or
    ((top.eq (Term.param h.empty)).and pair.ex.ex.neg)
  apply test.congr
  intro v hv
  simp only [Fin.cons_zero,drop_cons]
  have hm := hx.closed (drop v) (fun _ => hv _)
  change ((∃ a ∈ M, ∃ c ∈ M, ZFSet.pair a c = x (drop v) ∧ v 0 = coordinate b a c) ∨
    v 0 = ∅ ∧ ¬ ∃ a ∈ M, ∃ c ∈ M, ZFSet.pair a c = x (drop v)) ↔
    v 0 = part b (x (drop v))
  constructor
  · rintro (⟨a,_,c,_,e,hv⟩|⟨hv,no⟩)
    · rwa [← e,part_pair]
    · have ne : ¬ ∃ a : V × V, ZFSet.pair a.1 a.2 = x (drop v) := by
        rintro ⟨⟨a,c⟩,e⟩
        have t := inside a c (e.symm ▸ hm)
        exact no ⟨a,t.1,c,t.2,e⟩
      rwa [part,dite_eq_right ne]
  · intro e
    by_cases ok : ∃ a : V × V, ZFSet.pair a.1 a.2 = x (drop v)
    · obtain ⟨⟨a,c⟩,ep⟩ := ok
      have t := inside a c (ep.symm ▸ hm)
      exact Or.inl ⟨a,t.1,c,t.2,ep,by rw [e,← ep,part_pair]⟩
    · exact Or.inr ⟨by rw [e,part,dite_eq_right ok],fun ⟨a,_,c,_,ep⟩ => ok ⟨(a,c),ep⟩⟩

theorem Term.leftPart (hx : Term M x) (h : TransitiveZF M) :
    Term M fun v => Universe.leftPart (x v) :=
  part_term hx h false

theorem Term.rightPart (hx : Term M x) (h : TransitiveZF M) :
    Term M fun v => Universe.rightPart (x v) :=
  part_term hx h true

end Idempotent_Ultrafilters.Universe
