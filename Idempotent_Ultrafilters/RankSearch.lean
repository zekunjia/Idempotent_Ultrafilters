module

public import Idempotent_Ultrafilters.CouplingSearch
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.Order.WellFounded

/-! # A finite-query tree and ordinal certificates of failure -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law.Search

open Set Filter Words MeasureTheory
open scoped Topology

abbrev Node := Σ n : ℕ, Fin n → ℕ
abbrev Triple := (Word → Bool) × (ℕ → Bool) × (ℕ → ℕ)

variable (code : Word ↪ ℕ) (C : Set Triple) (q : Query)

/-- Survival depends only on the mask and reservoir bits below the node length. -/
def Live (u : Node) :=
  ∃ z ∈ C, (∀ i, code i < u.1 → z.1 i = q.1 i) ∧
    (∀ i, i < u.1 → z.2.1 i = q.2 i) ∧ ∀ i : Fin u.1, z.2.2 i.val = u.2 i

def Below (u v : Node) : Prop :=
  v.1 < u.1 ∧ (∀ i : Fin v.1, ∀ h : i.val < u.1, u.2 ⟨i,h⟩ = v.2 i) ∧ Live code C q u

def Certificate (r : Node → Ordinal.{0}) : Prop :=
  ∀ u v, Below code C q u v → r u < r v

variable {code C q}

theorem certificate_excludes {r : Node → Ordinal.{0}} (hr : Certificate code C q r)
    {z : ℕ → ℕ} (hz : (q.1,q.2,z) ∈ C) : False := by
  let u (n : ℕ) : Node := ⟨n,fun i => z i.val⟩
  have he (n : ℕ) : Below code C q (u (n+1)) (u n) :=
    ⟨Nat.lt_succ_self n,fun _ _ => rfl,_,hz,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp Ordinal.lt_wf).false
    ⟨r ∘ u,fun n => hr _ _ (he n)⟩

theorem chain_witness (hc : IsClosed C) {f : ℕ → Node}
    (hf : ∀ n, Below code C q (f (n+1)) (f n)) :
    ∃ z : ℕ → ℕ, (q.1,q.2,z) ∈ C := by
  have len : StrictMono fun n => (f n).1 := strictMono_nat_of_lt_succ fun n => (hf n).1
  have hl (n : ℕ) : n < (f (n+1)).1 := (Nat.lt_succ_self n).trans_le (len.id_le _)
  choose w hw ha hb he using fun n => (hf n).2.2
  let z := fun i : ℕ => (w i).2.2 i
  have hstable (i n : ℕ) (hin : i ≤ n) : (w n).2.2 i = z i := by
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hin ih =>
      have a := hin.trans_lt (hl n)
      have b := a.trans (hf (n+1)).1
      exact (he (n+1) ⟨i,b⟩).trans
        (((hf (n+1)).2.1 ⟨i,a⟩ b).trans ((he n ⟨i,a⟩).symm.trans ih))
  refine ⟨z,hc.mem_of_tendsto (f := w) (b := atTop) ?_ (Eventually.of_forall hw)⟩
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    (Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
      (tendsto_pi_nhds.mpr fun i => ?_))
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (code i)).mono fun n h =>
      (ha n i (h.trans_lt (hl n))).symm)
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono fun n h =>
      (hb n i (h.trans_lt (hl n))).symm)
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono fun n h =>
      (hstable i n h).symm)

theorem failed_iff_ranked (hc : IsClosed C) (c : Word ↪ ℕ) :
    (¬ ∃ z : ℕ → ℕ, (q.1,q.2,z) ∈ C) ↔ ∃ r, Certificate c C q r := by
  constructor
  · intro h
    have hw : WellFounded (Below c C q) := wellFounded_iff_isEmpty_descending_chain.mpr
      ⟨fun ⟨_,hf⟩ => h (chain_witness hc hf)⟩
    exact ⟨WellFounded.rank (Below c C q),fun _ _ he => WellFounded.rank_lt_of_rel he⟩
  · rintro ⟨r,hr⟩ ⟨_,hz⟩
    exact certificate_excludes hr hz

theorem failure_tree {F : Tests} (hm : ∀ i n, Measurable (fun s => F i s n))
    (ν : Measure Sample) [IsProbabilityMeasure ν] (c : Word ↪ ℕ) :
    ∃ D : Set Triple, IsClosed D ∧
      ∀ b : Query, (¬ Solvable F ν b) ↔ ∃ r, Certificate c D b r := by
  obtain ⟨D,hD,h⟩ := analytic_of_range
    (Γ := fun A X => Coupled ν (Paired F A X)) (analytic_solvable hm ν)
  refine ⟨D,hD,fun b => ?_⟩
  exact (not_congr (h b.1 b.2)).trans (failed_iff_ranked (q := b) hD c)

end Idempotent_Ultrafilters.Law.Search
