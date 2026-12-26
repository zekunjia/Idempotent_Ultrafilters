module

public import Idempotent_Ultrafilters.MassRowCountable
public import Idempotent_Ultrafilters.MassApproxBound

/-! # Fixed internal selectors for representatives and labels -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

variable (d : System N W v R)

noncomputable def events : V := Classical.choose
  (streams d.model d.stage.alg.family d.charge.coded)

theorem events_mem : d.events ∈ N :=
  (Classical.choose_spec (streams d.model d.stage.alg.family d.charge.coded)).1

theorem mem_events (s : V) : s ∈ d.events ↔ d.stage.Event s :=
  (Classical.choose_spec (streams d.model d.stage.alg.family d.charge.coded)).2 _

noncomputable def chooseIn {A : V} (ma : A ∈ N) (x : V) : V :=
  applyGraph (Classical.choose (d.choice.picks d.model A ma)) x

theorem chooseIn_mem {A x : V} (ma : A ∈ N) (mx : x ∈ N) (sub : x ⊆ A)
    (he : ∃ y, y ∈ x) : d.chooseIn ma x ∈ x :=
  (Classical.choose_spec (d.choice.picks d.model A ma)).2.2 x mx sub he

theorem chooseIn_term {A : V} (ma : A ∈ N) {k} {x : Env k → V} (hx : Term N x) :
    Term N fun u => d.chooseIn ma (x u) :=
  (Term.param (Classical.choose_spec (d.choice.picks d.model A ma)).1).app hx d.model
    (fun _ _ => (Classical.choose_spec (d.choice.picks d.model A ma)).2.1)

noncomputable def parts (t : V) : V :=
  ZFSet.sep (fun s => ∃ j, readAt t j = s) d.events

theorem part_event {t s : V} (h : s ∈ d.parts t) : d.stage.Event s :=
  (d.mem_events _).mp (ZFSet.mem_sep.mp h).1

noncomputable def sups (t : V) : V :=
  ZFSet.sep (d.stage.Least (d.parts t)) d.events

noncomputable def merge (t : V) := d.chooseIn d.events_mem (d.sups t)

variable {k : ℕ} {t : Env k → V}

theorem parts_term (ht : Term N t) : Term N fun u => d.parts (t u) := by
  apply (Term.param d.events_mem).comprehend d.model
  apply exNat d.model
  exact (ht.weaken.weaken.readAt ((first N (k+1)).num d.model) d.model).eq
    (first N k).weaken

theorem sups_term (ht : Term N t) : Term N fun u => d.sups (t u) :=
  (Term.param d.events_mem).comprehend d.model _ (d.stage.least_def
    (d.parts_term ht.weaken) (first N k) (fun _ _ _ => d.part_event))

theorem merge_term (ht : Term N t) : Term N fun u => d.merge (t u) :=
  d.chooseIn_term d.events_mem (d.sups_term ht)

theorem merge_least {x : V} (mx : x ∈ N) : d.stage.Least (d.parts x) (d.merge x) := by
  have m := (d.parts_term (Term.param mx)).closed Fin.elim0 (fun i => Fin.elim0 i)
  have s := (d.sups_term (Term.param mx)).closed Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨z,ez⟩ := d.stage.supremum (d.choice.dependentChoice d.model) m
    (fun _ => d.part_event)
  exact (ZFSet.mem_sep.mp (d.chooseIn_mem d.events_mem s
    (fun _ a => (ZFSet.mem_sep.mp a).1) ⟨z,ZFSet.mem_sep.mpr ⟨(d.mem_events z).mpr ez.1,ez⟩⟩)).2

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
