module

public import Idempotent_Ultrafilters.MassCut
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.RawGather

/-! # A single ground code for a family of lower cuts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

/-- Uniformity under substitution of any set-valued term. -/
def Internal (M : Set V) (w : V → ℝ) : Prop :=
  ∀ {k : ℕ} {x : Env k → V}, Term M x → Cut M (fun v => w (x v))

variable {M : Set V} {w : V → ℝ} {X L : V}

/-- Restriction to an arbitrary ground domain packs all strict rational
comparisons into one set, without coding real numbers as model objects. -/
theorem Internal.code (hw : Internal M w) (h : TransitiveZF M) (hx : X ∈ M) :
    ∃ L ∈ M, ∀ x ∈ X, ∀ i j : ℕ,
      ZFSet.pair x (ZFSet.pair (nat i) (nat j)) ∈ L ↔ frac i j < w x := by
  obtain ⟨P,hp,ep⟩ := cross_mem h h.infinity h.infinity
  let R (x y : V) := frac (num (leftPart y)) (num (rightPart y)) < w x
  have d : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    have y := Term.var M (1 : Fin 2)
    exact (hw (first M 1)).lower id ((y.leftPart h).num h) ((y.rightPart h).num h)
  obtain ⟨L,hl,el⟩ := relation_set h hx hp (R := R) d
  refine ⟨L,hl,?_⟩
  intro x ex i j
  rw [el]
  constructor
  · rintro ⟨x',_,y,_,r,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    simpa only [R,leftPart_pair,rightPart_pair,num_nat] using r
  · intro r
    exact ⟨_,ex,_,(ep _).mpr ⟨_,nat_mem_omega i,_,nat_mem_omega j,rfl⟩,
      by simpa only [R,leftPart_pair,rightPart_pair,num_nat],rfl⟩

/-- A code on X defines the extension by zero. There is no condition on
which pairs with first component outside X belong to the code. -/
theorem Internal.of_code (h : TransitiveZF M) (hx : X ∈ M) (hl : L ∈ M)
    (code : ∀ x ∈ X, ∀ i j : ℕ,
      ZFSet.pair x (ZFSet.pair (nat i) (nat j)) ∈ L ↔ frac i j < w x)
    (hn : ∀ x ∈ X, 0 ≤ w x) (hz : ∀ x, x ∉ X → w x = 0) :
    Internal M w := by
  intro k x tx
  constructor
  · intro v _
    by_cases e : x v ∈ X
    · exact hn _ e
    · exact (hz _ e).symm.le
  · intro l σ i j hi hj
    have u := tx.reindex σ
    apply ((u.mem (Term.param hx)).and
      ((u.pair (hi.pair hj h) h).mem (Term.param hl))).congr
    intro v hv
    by_cases e : x (v ∘ σ) ∈ X
    · exact (and_iff_right e).trans (code _ e _ _)
    · have nn := (Cut.fraction h hi hj).nonneg v hv
      simp only [e,false_and,hz _ e,not_lt.mpr nn]

end Idempotent_Ultrafilters.Universe.Mass
