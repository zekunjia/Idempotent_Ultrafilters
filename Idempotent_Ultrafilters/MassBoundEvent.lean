module

public import Idempotent_Ultrafilters.MassBoundBits

/-! # Clopen events testing a finite list of return equations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open scoped Classical
variable {M : Set V} {H B : V} {w : V → ℝ} {v : Mixed.Family}

variable {x F U : V} {k n : ℕ} {X : Set ℕ}

def agrees (t : Member B) (m : ℕ) (y : Sheet B) : Prop :=
  y (.inr (t,some m)) = y (.inr (t,none))

def event (s : ℕ → Member B) (a g : Member (masks M)) (X : Set ℕ) (k n : ℕ) :
    Set (Board M B) :=
  {b | ∃ m ≤ n, k ≤ m ∧ m ∈ X ∧ ∀ j < k,
    agrees (s j) m (side a b) ∧ agrees (s j) m (side g b)}

theorem event_clopen (s : ℕ → Member B) (a g : Member (masks M)) (X : Set ℕ) (k n : ℕ) :
    IsClopen (event s a g X k n) := by
  have d (t : Member B) (m : ℕ) (z : Member (masks M)) :
      IsClopen {b : Board M B | agrees t m (side z b)} := by
    have c : Continuous (fun b : Board M B =>
        (b (z,.inr (t,some m)), b (z,.inr (t,none)))) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact (isClopen_discrete {p : Bool × Bool | p.1 = p.2}).preimage c
  let S := {m : ℕ | m ≤ n ∧ k ≤ m ∧ m ∈ X}
  have fs : S.Finite := (finite_Iic n).subset fun _ e => e.1
  have eq : event s a g X k n =
      ⋃ m ∈ S, ⋂ j ∈ Iio k,
        {b | agrees (s j) m (side a b)} ∩ {b | agrees (s j) m (side g b)} := by
    ext b
    simp only [event,mem_ofPred_eq,mem_iUnion,mem_iInter,mem_Iio,mem_inter_iff,S]
    exact ⟨fun ⟨m,hm,km,mx,z⟩ => ⟨m,⟨hm,km,mx⟩,z⟩,
      fun ⟨m,⟨hm,km,mx⟩,z⟩ => ⟨m,hm,km,mx,z⟩⟩
  rw [eq]
  exact fs.isClopen_biUnion fun m _ => (finite_Iio k).isClopen_biInter fun j _ =>
    (d _ m a).inter (d _ m g)

theorem agrees_of_equation (h : TransitiveZF M) (sub : B ⊆ H)
    (g : Member (masks M)) (t : Member B) (m i : ℕ)
    (e : Equation M H (ZFSet.pair g.val t.val) m i x) :
    agrees t m (side g (board M H B i x)) := by
  simp only [Equation,leftPart_pair,rightPart_pair] at e
  rw [agrees,Bool.eq_iff_iff]
  simpa only [side,board,read,decide_eq_true_eq,pair_turn (empty_mask h) (sub t.property),
    symm_empty] using e.symm

theorem trial_included (h : TransitiveZF M) (sub : B ⊆ H) (s : ℕ → Member B)
    (g : Member (masks M)) (i : ℕ)
    (cover : ∀ j < k, ZFSet.pair ∅ (s j).val ∈ F ∧ ZFSet.pair g.val (s j).val ∈ F)
    (matchX : ∀ m ≤ n, nat m ∈ U ↔ m ∈ X) :
    trial M H F U k n i ⊆ ZFSet.sep
      (fun x => board M H B i x ∈ event s ⟨∅,empty_mask h⟩ g X k n) (world M H) := by
  intro x hx
  obtain ⟨hx,m,mn,km,mx,d⟩ := mem_trial.mp hx
  exact ZFSet.mem_sep.mpr ⟨hx,m,mn,km,(matchX m mn).mp mx,fun j hj =>
    ⟨agrees_of_equation h sub _ _ m i (d _ (cover j hj).1),
      agrees_of_equation h sub _ _ m i (d _ (cover j hj).2)⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
