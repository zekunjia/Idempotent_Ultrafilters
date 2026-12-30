module

public import Idempotent_Ultrafilters.LawLiteralTree
public import Idempotent_Ultrafilters.PrimaryZFPairing

/-! # Internal arithmetic of paired addresses and dormant slots -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Layout

variable {k : ℕ} {i j : Env k → ℕ}

theorem constant (h : TransitiveZF N) (c : ℕ) : Number N (fun _ : Env k => c) :=
  Term.param (nat_mem_model h c)

theorem pair_term (h : TransitiveZF N) (a : Number N i) (b : Number N j) :
    Number N fun u => Nat.pair (i u) (j u) :=
  (BinarySplit.standard_pairing h).inverse h a b

theorem split_term (h : TransitiveZF N) (a : Number N i) :
    (Number N fun u => (i u).unpair.1) ∧ Number N fun u => (i u).unpair.2 := by
  have p := (Term.param (BinarySplit.standard_pairing h)).readAt a h
  have e : ∀ n, Nat.pairEquiv.symm n = n.unpair := fun _ => rfl
  constructor
  · simpa only [e,readAt_graph,BinarySplit.entry,leftPart_pair,num_nat] using (p.leftPart h).num h
  · simpa only [e,readAt_graph,BinarySplit.entry,rightPart_pair,num_nat] using (p.rightPart h).num h

theorem back_term (h : TransitiveZF N) (a : Number N i) :
    Number N fun u => i u - 1 := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have p : Definable N fun u : Env (k+1) =>
      ∃ m : ℕ, (i (drop u) = m+1 ∨ (i (drop u) = 0 ∧ m = 0)) ∧ u 0 = nat m := by
    apply exNat h
    have m := (first N (k+1)).num h
    have t := a.lift.lift
    exact (((t.eq (m.succ h)).congr fun _ _ => nat_inj.eq_iff).or
      (((t.eq (constant h 0)).congr fun _ _ => nat_inj.eq_iff).and
        ((m.eq (constant h 0)).congr fun _ _ => nat_inj.eq_iff))).and
          ((first N k).weaken.eq m)
  apply p.congr
  intro u _
  change _ ↔ u 0 = nat (i (drop u) - 1)
  constructor
  · rintro ⟨m,t,s⟩
    rwa [show i (drop u) - 1 = m by omega]
  · exact fun s => ⟨_,by omega,s⟩

theorem half_term (h : TransitiveZF N) (a : Number N i) :
    Number N fun u => i u / 2 := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have p : Definable N fun u : Env (k+1) =>
      ∃ m : ℕ, (i (drop u) = m+m ∨ i (drop u) = m+m+1) ∧ u 0 = nat m := by
    apply exNat h
    have m := (first N (k+1)).num h
    have t := a.lift.lift
    have b := plus h m m
    exact (((t.eq b).congr fun _ _ => nat_inj.eq_iff).or
      ((t.eq (b.succ h)).congr fun _ _ => nat_inj.eq_iff)).and ((first N k).weaken.eq m)
  apply p.congr
  intro u _
  change _ ↔ u 0 = nat (i (drop u) / 2)
  constructor
  · rintro ⟨m,t,s⟩
    rwa [show i (drop u) / 2 = m by omega]
  · exact fun s => ⟨_,by omega,s⟩

theorem branch {p : Env k → Prop} [DecidablePred p] (d : Definable N p)
    (a : Number N i) (b : Number N j) : Number N fun u => if p u then i u else j u := by
  apply Term.of_graph
  · intro u hu
    dsimp only
    split
    · exact a.closed _ hu
    · exact b.closed _ hu
  have t : Definable N fun u : Env (k+1) => p (drop u) := d.reindex Fin.succ
  apply ((t.and ((first N k).eq a.lift)).or
    (t.neg.and ((first N k).eq b.lift))).congr
  intro u _
  change _ ↔ u 0 = nat (if p (drop u) then i (drop u) else j (drop u))
  by_cases e : p (drop u) <;> simp [e]

theorem eq_term (h : TransitiveZF N) (a : Number N i) (c : ℕ) :
    Definable N fun u => i u = c :=
  (a.eq (constant h c)).congr fun _ _ => nat_inj.eq_iff

end Circuit.Layout

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
