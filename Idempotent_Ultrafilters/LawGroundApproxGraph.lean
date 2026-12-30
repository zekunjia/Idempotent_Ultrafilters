module

public import Idempotent_Ultrafilters.LawGroundApproxDisplay

/-! # One ground-model function on term addresses and pairs of numbers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512


variable (d : System N W v R)

noncomputable def result (p : V) (m k : ℕ) :=
  select d (dictionary d p)
    (goal d (lookup d (leftPart p) (markAt p 0 - 1)) m) k

theorem result_term {l} {p : Env l → V} {m k : Env l → ℕ}
    (hp : Term N p) (hm : Number N m) (hk : Number N k) :
    Term N fun u => result d (p u) (m u) (k u) := by
  have h := d.model
  have a := lookup_term d (hp.leftPart h) (Layout.back_term h
    (mark_term h hp (Layout.constant h 0)))
  have r := row_term h (Term.param (coords_mem h d.universe_mem)) a hm
  exact select_term d (dictionary_term d hp)
    (diff_term h (Term.param d.visible_all.event.1)
      (toggle_term h r (d.answer_term a))) hk

theorem result_address (q : Position N) (m k : ℕ) :
    result d (address q) m k =
      select d (dictionary d (address q)) (goal d (Position.label d q).val m) k := by
  simp only [result,markAt,address,leftPart_pair,rightPart_pair,readAt_graph,num_nat,
    slots,Nat.add_sub_cancel,at_gate]

noncomputable def keyAt (p : V) (m k : ℕ) := ZFSet.pair p (ZFSet.pair (nat m) (nat k))

noncomputable def requests (N : Set V) :=
  ZFSet.prod (addresses N) (ZFSet.prod ZFSet.omega ZFSet.omega)

theorem requests_mem (h : TransitiveZF N) : requests N ∈ N :=
  ((Term.param (addresses_mem h)).product
    ((Term.param h.infinity).product (Term.param h.infinity) h)
    h).closed Fin.elim0 (fun i => Fin.elim0 i)

def Spec (G : V) : Prop :=
  Functional G ∧ ∀ (q : Position N) (m k : ℕ),
    ZFSet.pair (keyAt (address q) m k) (result d (address q) m k) ∈ G

theorem specification : ∃ G ∈ N, Spec d G := by
  let F (u : V) :=
    result d (leftPart u) (num (leftPart (rightPart u))) (num (rightPart (rightPart u)))
  have h := d.model
  have t : Term N (fun u : Env 1 => F (u 0)) := by
    have p := first N 0
    have q := p.rightPart h
    exact result_term d (p.leftPart h) ((q.leftPart h).num h) ((q.rightPart h).num h)
  have f : Term N (fun u : Env 1 => ZFSet.pair (u 0) (F (u 0))) := (first N 0).pair t h
  obtain ⟨G,mG,eG⟩ := f.image h (requests_mem h)
  refine ⟨G,mG,?_,?_⟩
  · intro a b c u v
    obtain ⟨x,_,e⟩ := (eG _).mp u
    obtain ⟨y,_,r⟩ := (eG _).mp v
    simp only [ZFSet.pair_inj] at e r
    grind
  intro q m k
  exact (eG _).mpr ⟨_,ZFSet.pair_mem_prod.mpr ⟨address_mem q h,
    ZFSet.pair_mem_prod.mpr ⟨nat_mem_omega m,nat_mem_omega k⟩⟩,
    by simp [F,keyAt]⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
