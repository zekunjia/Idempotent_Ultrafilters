module

public import Idempotent_Ultrafilters.MassLedgerSupply
public import Idempotent_Ultrafilters.MassBoardRecurrence

/-! # Reading every registry test on the original simultaneous board -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set MeasureTheory Words Law.Orbit Filter Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace SupplyReturn

variable (d : System N W v R)

noncomputable def feed (b : Board N d.B) : Signals N (carrier d.model) :=
  (indexing d.model).duplicate d.model (LiteralCharge.evaluate d b)

theorem feed_measurable : Measurable (feed d) :=
  ((indexing d.model).duplicate_measurable d.model).comp (LiteralCharge.evaluate_measurable d)

theorem supplied_eq : supplied d = d.table.map (feed d) :=
  Law.Cube.map_map _ ((indexing d.model).duplicate_measurable d.model)
    (LiteralCharge.evaluate_measurable d)

theorem seed (g : Member (masks N)) :
    ∀ᵐ b ∂d.table.toMeasure, ∀ n,
      side g b (.inl n) = Syntax.shifted g (feed d b) n := by
  obtain ⟨x,mx⟩ := g
  obtain ⟨J,rfl⟩ := subset_omega_iff.mp (mem_masks.mp mx).2
  have hj : J ∈ reals N := (mem_masks.mp mx).1
  filter_upwards [d.reads.shifts d.model d.charge hj] with b hb
  intro n
  change side (shift hj) b (.inl n) =
    (side (origin d.model) b (.inl n) ^^ Decidable.decide (nat n ∈ real J))
  rw [hb]
  by_cases a : n ∈ J <;> simp [mem_real,a]

variable {f : ℕ → Position N} {C : Listing}

noncomputable def view (f : ℕ → Position N) (g : Member (masks N)) (b : Board N d.B) :=
  sample numbers.toEmbedding (Position.label d ∘ f) (side g b)

theorem answer (l : Position.Lists f C) {b : Board N d.B}
    (e : ∀ i, LiteralCharge.evaluate d b (LiteralCharge.denote i) = LiteralCharge.bit d i b)
    (g : Member (masks N)) (t : Member (carrier d.model)) (i : ℕ)
    (p : C.term i = (indexing d.model).term t) :
    (view d f g b).2 i = feed d b (.inr (g,t)) := by
  have eq : LiteralCharge.denote (.inr (g,f i)) =
      .inr (g,(indexing d.model).denote d.model t) :=
    congrArg Sum.inr (Prod.ext rfl (Subtype.ext ((l.eq i).symm.trans p)))
  have a := e (.inr (g,f i))
  rw [eq] at a
  exact a.symm

theorem arguments (l : Position.Lists f C) {b : Board N d.B}
    (e : ∀ i, LiteralCharge.evaluate d b (LiteralCharge.denote i) = LiteralCharge.bit d i b)
    (g : Member (masks N)) (seed : ∀ n, side g b (.inl n) = Syntax.shifted g (feed d b) n)
    (t : Member (carrier d.model)) (i : ℕ) (p : C.term i = (indexing d.model).term t) :
    ((view d f g b).1,C.answers i (view d f g b)) =
      (indexing d.model).localSample g t (feed d b) := by
  refine Prod.ext (funext fun j => seed (numbers j)) (funext fun j => ?_)
  have a := Circuit.child C i j
  rw [p,(indexing d.model).child] at a
  change ((C.index i j).map (view d f g b).2).getD false =
    Syntax.lookup g (feed d b) (readAt ((indexing d.model).wire t.val) j)
  unfold Syntax.lookup
  cases u : C.index i j with
  | none =>
    rw [u] at a
    split <;> simp_all only [dite_true,dite_false,Option.map_none,Option.getD_none,
      reduceCtorEq]
  | some k =>
    rw [u,Option.map_some] at a
    split
    · rename_i m
      rw [dite_eq_left m] at a
      exact answer d l e g _ k (Option.some.inj a.symm)
    · rename_i m
      simp only [dite_eq_right m,reduceCtorEq] at a

end SupplyReturn

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
