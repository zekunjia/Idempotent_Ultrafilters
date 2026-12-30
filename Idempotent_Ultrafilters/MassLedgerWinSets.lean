module

public import Idempotent_Ultrafilters.MassLedgerSearchBook

/-! # The finite Boolean expression underlying a successful board demand -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set Demand

variable {N : Set V} {B a : V}

def allowed (a : V) (n : ℕ) : Set ℕ :=
  {m | m ≤ n ∧ start a ≤ m ∧ nat m ∈ base a}

theorem allowed_finite (a : V) (n : ℕ) : (allowed a n).Finite :=
  (finite_Iic n).subset fun _ e => e.1

def boardEquation (N : Set V) (B j : V) (m : ℕ) : Set (Board N B) :=
  {b | ∀ g : Member (masks N), ∀ t : Member B,
    ZFSet.pair g.val t.val = j → agrees t m (side g b)}

theorem boardEquation_pair (g : Member (masks N)) (t : Member B) (m : ℕ) :
    boardEquation N B (ZFSet.pair g.val t.val) m = {b | agrees t m (side g b)} := by
  ext b
  refine ⟨fun e => e g t rfl,fun e u v p => ?_⟩
  obtain ⟨s,h⟩ := ZFSet.pair_inj.mp p
  rwa [Subtype.ext s,Subtype.ext h]

theorem wins_eq (N : Set V) (B a : V) (n : ℕ) :
    wins N B a n = ⋃ m ∈ allowed a n, ⋂ j ∈ {j : V | j ∈ tests a}, boardEquation N B j m := by
  ext b
  simp only [wins,mem_ofPred_eq,mem_iUnion,mem_iInter,allowed,boardEquation]
  constructor
  · rintro ⟨m,mn,km,mu,e⟩
    exact ⟨m,⟨mn,km,mu⟩,fun j hj g t p => e g t (p.symm ▸ hj)⟩
  · rintro ⟨m,⟨mn,km,mu⟩,e⟩
    exact ⟨m,mn,km,mu,fun g t p => e _ p g t rfl⟩

theorem wins_clopen (h : Valid N (masks N) B a) (n : ℕ) : IsClopen (wins N B a n) := by
  rw [wins_eq]
  apply (allowed_finite a n).isClopen_biUnion
  intro m _
  have fin : {j : V | j ∈ tests a}.Finite := h.2.1
  apply fin.isClopen_biInter
  intro j hj
  obtain ⟨g,hg,t,ht,rfl⟩ := ZFSet.mem_prod.mp (h.2.2.1 hj)
  let u : Member (masks N) := ⟨g,hg⟩
  let v : Member B := ⟨t,ht⟩
  change IsClopen (boardEquation N B (ZFSet.pair u.val v.val) m)
  rw [boardEquation_pair]
  have c : Continuous (fun b : Board N B =>
      (b (u,.inr (v,some m)), b (u,.inr (v,none)))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact (isClopen_discrete {p : Bool × Bool | p.1 = p.2}).preimage c

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
