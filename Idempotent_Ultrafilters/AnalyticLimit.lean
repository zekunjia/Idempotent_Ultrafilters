module

public import Idempotent_Ultrafilters.Extract
public import Idempotent_Ultrafilters.RowRegenerate
public import Idempotent_Ultrafilters.DisjointLimit
public import Idempotent_Ultrafilters.Representation

/-! # Analytic projections along a selective ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Filter Set

variable {p v : UF}

theorem Represented.splits (hv : Represented p v) (hp : IsSelective p) (hf : Free v) :
    Splits p {u | Represented p u ∨ Generated p u} v := by
  obtain ⟨t,ht,he,hn⟩ := exists_minimal hv hf
  let f := fun i (x : Mask) => (t i).eval p (bits x)
  have hm (i) : Monotone (f i) := by
    intro x y hxy
    apply (ht i).eval
    intro j
    rw [Bool.le_iff_imp,bits_true,bits_true]
    exact fun hj => hxy hj
  obtain ⟨B,hb,w,u,hl,hu⟩ := extract hp (f := f) he hm hn
  obtain ⟨D,H,hh,hd,hs⟩ := hl.disjoint hp (mem_of_superset hu (fun _ h => h.1))
  refine ⟨u,D,_,inter_mem hh hu,hl,?_,hs.mono inter_subset_left⟩
  intro i hi
  refine ⟨Or.inl ?_,hd i hi.1⟩
  exact row_represented hp (t i) (ht i) (hn i) B w hb hi.2.1
    (regular_fill (hm i) (hn i) hb w) hi.2.2

theorem Represented.generated (hv : Represented p v) (hp : IsSelective p) :
    Generated p v :=
  generated_of_split hp.1 (fun _ h => h.splits hp) hv

/-- Projecting an analytic relation along a selective ultrafilter cannot
produce a free additive idempotent. -/
theorem analytic_limit {Γ : Bits → Bits → Prop} (hp : IsSelective p) (h : Analytic Γ)
    (hv : ∀ a, supp a ∈ v ↔ ∃ y, supp y ∈ p ∧ Γ a y)
    (hf : Free v) : Generated p v ∧ ¬ Idempotent v := by
  have hg := (represented hp h hv).generated hp
  exact ⟨hg,hg.not_idempotent hp hf⟩

end Idempotent_Ultrafilters.Selective
