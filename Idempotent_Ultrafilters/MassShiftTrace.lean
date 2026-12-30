module

public import Idempotent_Ultrafilters.MassBoundReflection
public import Idempotent_Ultrafilters.MassConsistent

/-! # An internally traceable limit of successful shifts -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set Demand Track Filter Sample.MenuTable
open scoped Classical

variable {W N : Set V} {P H B : V} {w : V → ℝ} {s : ℕ → V}
  {A X : Set ℕ} {u : ℕ → ℕ}

def FitsAt (P : V) (X : Set ℕ) (t : ℕ → V) (u : ℕ → ℕ) (l : ℕ) (g : V) :=
  (∀ i < l, nat i ∈ g ↔ rightPart (t i) = nat 1) ∧
    ∀ k < l, ∃ b ∈ P, Fits X t g b k (u k)

theorem shift_trace (h : TransitiveZF W) (hc : InternalChoice W)
    (mm : masks N ∈ W) (mp : P ∈ W) (mx : X ∈ reals W)
    {t : ℕ → V} (mt : omegaGraph t ∈ W) (mu : MapCode W u)
    (ok : ∀ n, check (masks N) P n X t u) :
    ∃ p : Ultrafilter V, Trace W p.toFilter ∧ (∀ᶠ g in p, g ∈ masks N) ∧
      ∀ l, ∀ᶠ g in p, FitsAt P X t u l g := by
  let Q (a g : V) := FitsAt P X t u (num a) g
  have form {k} {a g : Env k → V} (ma : Term W a) (mg : Term W g) :
      Definable W fun v => Q (a v) (g v) := by
    have i := (first W k).num h
    have lt := (i.mem (ma.num h).lift).congr fun _ _ => nat_mem
    apply Definable.and
    · apply allNat h
      exact lt.imp ((Term.mem i mg.weaken).iff
        (((Diagonal.term h mt i).rightPart h).eq (Term.param (nat_mem_model h 1))))
    apply allNat h
    apply lt.imp
    apply Tower.bex h (Term.param mp)
    simpa only [show readAt (omegaGraph t) = t from funext (readAt_graph t)] using fits_def h (X := fun _ => X) (Term.param mx)
      (Term.param mt) mg.weaken.weaken (first W (k+1)) i.lift (apply_number h mu i.lift)
  have sat (F) (_ : F ⊆ ZFSet.omega) (fin : FiniteV F) : ∃ g ∈ masks N, ∀ a ∈ F, Q a g := by
    obtain ⟨l,b⟩ := (fin.image num).bddAbove
    obtain ⟨g,hg,d,e⟩ := all_checks.mp ok l
    refine ⟨g,hg,fun a ha => ?_⟩
    have le : num a ≤ l := b ⟨a,ha,rfl⟩
    exact ⟨fun i hi => d i (lt_of_lt_of_le hi le),fun j hj => e j (lt_of_lt_of_le hj le)⟩
  obtain ⟨p,tr,ev,z⟩ := consistent h hc h.infinity mm form sat
  exact ⟨p,tr,ev,fun l => by simpa only [Q,num_nat] using z _ (nat_mem_omega l)⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
