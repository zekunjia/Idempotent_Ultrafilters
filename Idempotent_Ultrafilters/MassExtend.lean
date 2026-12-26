module

public import Idempotent_Ultrafilters.MassDemand
public import Idempotent_Ultrafilters.MassTrialWindow
public import Idempotent_Ultrafilters.MassGood

/-! # Extension of partial laws from finite lists of translated tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Demand

variable {H B t W : V} {w : V → ℝ}

def FiniteStep (M : Set V) (H W B t : V) (w : V → ℝ) :=
  ∀ L, FiniteV L → (∀ a ∈ L, Valid M W (insert t B) (leftPart a)) →
    ∃ v, Charge M (world M H) v ∧ ∀ a ∈ L,
      Check (active M H B) w (respects M H (insert t B)) (window M H) a v

theorem extend_of_step (h : TransitiveZF M) (hc : InternalChoice M)
    (mh : H ∈ M) (mb : B ∈ M) (sub : B ⊆ H) (ht : t ∈ H) (fresh : t ∉ B)
    (mw : W ∈ M) (ne : ∃ U, U ∈ W)
    (hw : Charge M (world M H) w) (good : Good M H W B w) (r : Ready M H B w t)
    (sat : FiniteStep M H W B t w) :
    ∃ v, Charge M (world M H) v ∧ Good M H W (insert t B) v ∧
      ∀ A ∈ active M H B, v A = w A := by
  have mt := insert_mem h (h.transitive mh ht) mb
  obtain ⟨D,md,ok,all⟩ := registry h mt mw
  have e : (∅ : V) ⊆ ZFSet.prod (masks M) (insert t B) :=
    fun _ hx => False.elim (ZFSet.notMem_empty _ hx)
  obtain ⟨U,mu⟩ := ne
  have nd := all _ (empty_mask h) _ FiniteV.empty e _ mu 0
  have alg := active_alg h mh mb
  have win (a) (ma : a ∈ D) := trial_window h mh mb sub ht fresh hw good.1 good.2.1 r
    (ok a ma).2.1 (ok a ma).2.2.1 (h.transitive mw (ok a ma).2.2.2) (start a)
  obtain ⟨v,hv,eq,sol⟩ := compact_windows (P := respects M H (insert t B)) h hc
    alg hw md ⟨_,nd⟩ (window_term h mh) win
    (fun a ma => Invariant.closed h mh (ok a ma).1)
    (fun ta tc => Invariant.at_def h mh (ta.leftPart h) (Term.param mt) tc) (by
      intro L sl fin
      apply sat L fin
      intro a ha
      obtain ⟨b,mb,_,_,rfl⟩ := ZFSet.mem_prod.mp (sl ha)
      rw [leftPart_pair]
      exact ok b mb)
  refine ⟨v,hv,⟨?_,?_,?_⟩,eq⟩
  · intro g mg
    simpa only [respects,mask,Demand.code,leftPart_pair] using
      (sol _ (all g mg _ FiniteV.empty e _ mu 0)).1
  · intro b hb m
    have ready : Ready M H B w b := (ZFSet.mem_insert_iff.mp hb).elim
      (fun e => e.symm ▸ r) (good.2.1 b)
    exact (ready m).transfer alg (active_mono M H (fun _ hb => ZFSet.mem_insert_of_mem t hb)) eq
  · intro F fin inc X mx k
    simpa only [window,tests,base,start,Demand.code,leftPart_pair,rightPart_pair,num_nat] using
      (sol _ (all _ (empty_mask h) F fin inc X mx k)).2

end Idempotent_Ultrafilters.Universe.Mass
