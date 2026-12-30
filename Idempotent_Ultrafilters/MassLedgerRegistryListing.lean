module

public import Idempotent_Ultrafilters.MassLedgerRegistryIndex
public import Idempotent_Ultrafilters.UniverseHeredGraph

/-! # Hereditary smallness and externally coded sublistings of the registry -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry

open ForcingName Set Words Law.Orbit Circuit
open scoped Classical

variable {N : Set V}

set_option synthInstance.maxSize 512

private theorem raw_small (h : TransitiveZF N) (hc : InternalChoice N) (P : Program N) :
    HeredSmall N P.raw := by
  apply HeredSmall.omegaGraph h hc P.inside
  intro i
  have m := (Layout.Graft.array (k := 0) h P.inside (Layout.constant h i)).closed
    Fin.elim0 (fun j => Fin.elim0 j)
  exact HeredSmall.omegaGraph h hc m (fun j => (HeredSmall.omega h).down (nat_mem_omega _))

theorem hered (h : TransitiveZF N) (hc : InternalChoice N) :
    ∀ t ∈ carrier h, HeredSmall N t := by
  intro t ht
  obtain ⟨L,i,_,rfl⟩ := (index h t).mp ht
  exact HeredSmall.pair h hc (HeredSmall.pair h hc (raw_small h hc L.shape)
    (HeredSmall.pair h hc (raw_small h hc L.tests) (raw_small h hc L.directory)))
    ((HeredSmall.omega h).down (nat_mem_omega i))

open Layout Ground

/-- Only the individual codes need to belong to the ground model; the
sequence of addresses is formed directly from the three tables in W. -/
theorem addresses {W : Set V} (h : TransitiveZF N) (w : TransitiveZF W)
    {t : ℕ → Law.Term} {F : ℕ → External.Family} (c : ∀ i, Coded N (t i) (F i))
    (paths : omegaGraph (fun n => real (Ground.domain (t n))) ∈ W)
    (values : omegaGraph (fun n => labels (F n)) ∈ W) :
    ∃ s : ℕ → Member (carrier h), omegaGraph (fun i => (s i).val) ∈ W ∧
      ∀ i, (indexing h).term (s i) = t i := by
  let g (n) := compile h (c n)
  have x := ((Universe.first W 0).num w).lift.lift
  have y := ((Universe.first W 1).num w).lift
  have z := (Universe.first W 2).num w
  have s : omegaGraph (fun n => (g n).shape.raw) ∈ W := by
    apply omegaGraph_of_term w
    apply Term.graph_by w
    apply Term.graph_by w
    exact shape_num w (t := fun v => t (num (drop (drop v) 0))) (Graft.array w paths x) y z
  have b : omegaGraph (fun n => (g n).tests.raw) ∈ W := by
    apply omegaGraph_of_term w
    apply Term.graph_by w
    apply Term.graph_by w
    exact matrix_num w (f := fun v => F (num (drop (drop v) 0))) (Graft.array w values x) y z
  have d : omegaGraph (fun n => (g n).directory.raw) ∈ W :=
    omegaGraph_of_term w (Term.param (table w External.directoryMatrix (dir_num w)))
  let a (i : ℕ) : Member (carrier h) :=
    ⟨address (g i) 0,(live h (g i) 0).mpr (exact_root h (c i)).1⟩
  refine ⟨a,?_,fun i => (value h (x := a i) (L := g i) (i := 0) rfl).trans
    (exact_root h (c i)).2⟩
  apply omegaGraph_of_term w
  have k := (Universe.first W 0).num w
  exact ((Graft.array w s k).pair ((Graft.array w b k).pair (Graft.array w d k) w) w).pair
    (Layout.constant w 0) w

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Registry
