module

public import Idempotent_Ultrafilters.MassLedgerSpaceBool

/-! # Finite Boolean operations on a common sequence of approximants -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Realization

open ForcingName Set

variable {N : Set V} {d : Model N} {z : Realization d}

/-- A pointwise test of the approximants together with the event it represents. -/
def Represents (z : Realization d) (p : ℕ → V → Prop) (A : Set d.Sample) :=
  z.Meaning (omegaGraph fun i => ZFSet.sep (p i) d.stage.X) A

theorem Meaning.represents {s : V} {A : Set d.Sample} (h : z.Meaning s A) :
    z.Represents (fun i x => x ∈ readAt s i) A := by
  have e (i : ℕ) : ZFSet.sep (fun x => x ∈ readAt s i) d.stage.X = readAt s i := by
    ext x
    rw [ZFSet.mem_sep]
    exact and_iff_right_of_imp (fun u => d.stage.alg.sub _ (h.event.2.2.1 i) u)
  simpa only [Represents,e,← h.event.2.1] using h

namespace Represents

variable {ι : Type*} {p : ι → ℕ → V → Prop} {A : ι → Set d.Sample} {S : Set ι}

theorem some (fin : S.Finite) (e : ∀ j ∈ S, z.Represents (p j) (A j)) :
    z.Represents (fun i x => ∃ j ∈ S, p j i x) (⋃ j ∈ S, A j) := by
  unfold Represents at *
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty]
    convert z.meaning_empty using 1
    apply congrArg omegaGraph
    funext i
    ext x
    simp
  | @insert j S _ _ ih =>
    rw [biUnion_insert]
    convert (e j (Or.inl rfl)).join (ih fun k hk => e k (Or.inr hk)) using 1
    apply congrArg omegaGraph
    funext i
    ext x
    simp only [readAt_graph,ZFSet.mem_union,ZFSet.mem_sep,exists_mem_insert]
    tauto

theorem all (fin : S.Finite) (e : ∀ j ∈ S, z.Represents (p j) (A j)) :
    z.Represents (fun i x => ∀ j ∈ S, p j i x) (⋂ j ∈ S, A j) := by
  unfold Represents at *
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    rw [biInter_empty]
    convert z.meaning_all using 1
    apply congrArg omegaGraph
    funext i
    ext x
    simp
  | @insert j S _ _ ih =>
    rw [biInter_insert]
    have a := e j (Or.inl rfl)
    have b := ih fun k hk => e k (Or.inr hk)
    convert a.diff (a.diff b) using 1
    · apply congrArg omegaGraph
      funext i
      ext x
      simp only [readAt_graph,readAt_diff,ZFSet.mem_sdiff,ZFSet.mem_sep,forall_mem_insert]
      tauto
    · ext x
      simp only [mem_inter_iff,mem_sdiff]
      tauto

end Represents

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger.Realization
