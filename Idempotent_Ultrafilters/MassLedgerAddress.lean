module

public import Idempotent_Ultrafilters.MassLedgerSelector
public import Idempotent_Ultrafilters.TransferExtraRelocate
public import Idempotent_Ultrafilters.RelTagReading

/-! # Coded addresses for all ledger row entries -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set MeasureTheory Filter Words Law.Orbit
open scoped Classical Topology

variable {N W : Set V}

set_option synthInstance.maxSize 512

namespace Registry.Chart

variable {h₀ : TransitiveZF N} {hc₀ : InternalChoice N}
    {ν : ProbabilityMeasure (Signals N (carrier h₀))} (c : Chart h₀ hc₀ ν)

variable {s : ℕ → Member (carrier h₀)}

/-- A single outer graph indexes the constant copies of all row entries.
The tests for being such a copy belong to the smaller model. -/
theorem row_addresses (hW : TransitiveZF W) (sub : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) (onto : Function.Surjective s)
    (hm : N.Countable) :
    ∃ f, MapCode W f ∧ ∀ i k,
      c.Reads (s (f (Bases.cell i k))).val (c.row (s i).val k) := by
  obtain ⟨B,mB,e⟩ := c.relation
  let a (i : ℕ) := c.row (s i).val
  have internal : Endomap N (fun u => omegaGraph (c.row u)) := by
    intro k t ht
    apply Term.graph_by h₀
    exact c.row_term ht.weaken ((first N k).num h₀)
  have ma : omegaGraph (fun i => omegaGraph (a i)) ∈ W :=
    Endomap.outer_sequence h₀ hW sub (mem h₀)
      (u := fun u => omegaGraph (c.row u)) internal ms (fun i => (s i).property)
  let P (n j : ℕ) := ∀ i k, n = Bases.cell i k → ZFSet.pair (s j).val (a i k) ∈ B
  have t : Diagonal.BinaryTest W P := by
    intro k n j hn hj
    apply allNat hW
    apply allNat hW
    have i := ((first W k).num hW).lift
    have u := (first W (k+1)).num hW
    apply ((hn.lift.lift.eq (numbered hW i u)).congr (Q := fun v =>
      n (drop (drop v)) = Bases.cell (num (drop v 0)) (num (v 0))) fun _ _ => nat_inj.eq_iff).imp
    have r := (Diagonal.term hW ma i).readAt u hW
    simp only [readAt_graph] at r
    exact (Term.param (sub mB)).relation (Diagonal.term hW ms hj.lift.lift) r hW
  have data (j i k) : ZFSet.pair (s j).val (a i k) ∈ B ↔ c.Reads (s j).val (a i k) :=
    e _ _ (c.row_meaning (s i) k).event
  have total (n : ℕ) : ∃ j, P n j := by
    by_cases u : ∃ i k, n = Bases.cell i k
    · obtain ⟨i,k,rfl⟩ := u
      have ep := (c.row_meaning (s i) k).event
      obtain ⟨b,mb,eq⟩ := (c.atlas hm).complete (fun _ => a i k)
        (constant_mem h₀ ep.1) (fun _ => ep)
      obtain ⟨j,ej⟩ := onto ⟨b,mb⟩
      refine ⟨j,fun x y w => ?_⟩
      obtain ⟨rfl,rfl⟩ := Bases.cell_injective w
      apply (data _ _ _).mpr
      rw [ej]
      intro m
      have em := (c.row_meaning ⟨b,mb⟩ m).event
      exact ⟨(below_iff h₀ c.model.stage.alg c.charge em.2 ep.2).mp (eq m).1,
        (below_iff h₀ c.model.stage.alg c.charge ep.2 em.2).mp (eq m).2⟩
    exact ⟨0,fun i k w => (u ⟨i,k,w⟩).elim⟩
  have g : Unary W (Diagonal.pick total) := Diagonal.least hW t total
  exact ⟨_,g.graph_mem hW,fun i k =>
    (data _ i k).mp (Diagonal.pick_spec total _ i k rfl)⟩

/-- A realizing sample answers a constant row according to any one of
its sufficiently late tests. No genericity assumption on H is needed. -/
theorem address (hW : TransitiveZF W) (sub : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) (onto : Function.Surjective s)
    (hm : N.Countable) (C : Listing) :
    ∃ f, MapCode W f ∧ ∀ (H : Set c.model.stage.P) (z : Law.Sample),
      (∀ i, z.2 i = true ↔ c.model.stage.Hit H (c.yes (s i).val)) →
      (∀ i m, C.tests i z m = true ↔ c.model.stage.Hit H (c.row (s i).val m)) →
      (∃ Y, Law.Realizes C.tests z Y) →
      ∀ i m, C.tests i z m = Rel.Profile.Tag.reading f i z m := by
  obtain ⟨f,mf,copy⟩ := c.row_addresses hW sub ms onto hm
  refine ⟨f,mf,?_⟩
  rintro H z _ hit ⟨Y,inf,ok⟩ i m
  let j := f (Bases.cell i m)
  obtain ⟨b,p⟩ := ok j
  obtain ⟨n,hn,ny⟩ := Diagonal.high inf b
  change C.tests i z m = z.2 j
  rw [← p n ny hn,Bool.eq_iff_iff,hit,hit]
  have x := (c.row_meaning (s i) m).event
  have y := (c.row_meaning (s j) n).event
  have l := (below_iff h₀ c.model.stage.alg c.charge x.2 y.2).mpr (copy i m n).2
  have r := (below_iff h₀ c.model.stage.alg c.charge y.2 x.2).mpr (copy i m n).1
  exact ⟨fun a => a.mono x y l,fun a => a.mono y x r⟩

end Registry.Chart

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
