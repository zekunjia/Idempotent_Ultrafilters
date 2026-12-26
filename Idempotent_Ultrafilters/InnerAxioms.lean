module

public import Idempotent_Ultrafilters.HereditaryHull

/-! # The power set, union and pairing axioms in the hereditary class -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Visible

variable {S : Set V} {x y : V}

theorem pairing (hv : Visible M S) (h : TransitiveZF M)
    (hx : x ∈ inner M S) (hy : y ∈ inner M S) :
    ({x,y} : V) ∈ inner M S := by
  apply hv.close h
  · exact ⟨h.pairing _ (inner_sub hx) _ (inner_sub hy),
      (top M S 0).eq ((hull_expr (inner_hull hx)).unordered (hull_expr (inner_hull hy)) h)⟩
  · intro z hz
    rcases ZFSet.mem_pair.mp hz with rfl | rfl
    · exact hx
    · exact hy

theorem unions (hv : Visible M S) (h : TransitiveZF M)
    (hx : x ∈ inner M S) : ZFSet.sUnion x ∈ inner M S := by
  apply hv.by_mem h (h.unions _ (inner_sub hx))
  · have e : Expr M S (fun _ : Env 1 => x) := hull_expr (inner_hull hx)
    exact (e.someIn h (fun v b => v 0 ∈ b) ((top M S 0).weaken.mem (top M S 1))).congr
      fun _ _ => ZFSet.mem_sUnion.symm
  · intro z hz
    obtain ⟨b,hb,hz⟩ := ZFSet.mem_sUnion.mp hz
    exact inner_down (inner_down hx hb) hz

theorem power (hv : Visible M S) (h : TransitiveZF M)
    (hx : x ∈ inner M S) : ∃ y ∈ inner M S, ∀ z, z ∈ y ↔ z ∈ inner M S ∧ z ⊆ x := by
  have test := hv.test h (top M S 0)
  obtain ⟨B,hb,e⟩ := h.power _ (inner_sub hx)
  obtain ⟨D,hd,ed⟩ := test.forget.separate h hb
  have desc (z : V) : z ∈ D ↔ z ∈ inner M S ∧ z ⊆ x := by
    rw [ed,e]
    exact ⟨fun hz => ⟨hz.2,hz.1.2⟩,fun hz => ⟨⟨inner_sub hz.1,hz.2⟩,hz.1⟩⟩
  refine ⟨D,hv.by_mem h hd ?_ (fun _ hz => ((desc _).mp hz).1),desc⟩
  apply (test.and ((top M S 0).allIn h (fun _ b => b ∈ x)
    ((top M S 1).mem (hull_expr (inner_hull hx))))).congr
  exact fun v _ => (desc (v 0)).symm

end Visible

end Idempotent_Ultrafilters.Universe
