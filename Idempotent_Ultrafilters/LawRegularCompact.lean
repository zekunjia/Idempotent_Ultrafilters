module

public import Idempotent_Ultrafilters.LawRegularCode

/-!
# The compact body of a closed internal family

Every finite test records which strings have witnesses in the given
model. Their common body may also contain external branches, so membership
is identified with the original family only on the model's reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName MeasureTheory Set Filter
open scoped Topology

def bits (x : ℕ → Bool) : Set ℕ := {i | x i = true}

def level (K : Mixed.Family) (n : ℕ) : Set (ℕ → Bool) :=
  {x | ∃ A ∈ K, Matches (front n x) A}

def body (K : Mixed.Family) : Set (ℕ → Bool) := ⋂ n, level K n

theorem level_clopen (K : Mixed.Family) (n : ℕ) : IsClopen (level K n) := by
  have c : Continuous (front n) := continuous_pi fun i => continuous_apply i.val
  exact (isClopen_discrete {b | ∃ A ∈ K, Matches b A}).preimage c

theorem body_compact (K : Mixed.Family) : IsCompact (body K) :=
  (isClosed_iInter fun n => (level_clopen K n).1).isCompact

theorem level_anti (K : Mixed.Family) : Antitone (level K) := by
  rintro n m h x ⟨A,a,b⟩
  exact ⟨A,a,fun i => b ⟨i.val,i.isLt.trans_le h⟩⟩

variable {M : Set V} {K : Mixed.Family} {x : ℕ → Bool}

theorem Closed.mem_body (hk : Closed M K) (mx : bits x ∈ reals M) :
    x ∈ body K ↔ bits x ∈ K := by
  rw [body,mem_iInter]
  constructor
  · intro e
    apply hk.2.2 _ mx
    intro n
    obtain ⟨A,h,a⟩ := e n
    exact ⟨A,h,fun i hi => a ⟨i,hi⟩⟩
  · exact fun e n => ⟨bits x,e,fun _ => Iff.rfl⟩

theorem body_union (A B : Mixed.Family) :
    body A ∪ body B = ⋂ n, level A n ∪ level B n := by
  ext x
  simp only [body,mem_union,mem_iInter]
  constructor
  · exact fun e n => e.imp (· n) (· n)
  intro e
  by_cases h : ∀ n, x ∈ level A n
  · exact Or.inl h
  obtain ⟨n,hn⟩ := not_forall.mp h
  exact Or.inr fun m => level_anti B (le_max_right n m)
    ((e _).resolve_left fun hx => hn (level_anti A (le_max_left n m) hx))

theorem level_mass (ν : CantorLaw) (K : Bool → Mixed.Family) (n : ℕ) :
    (ν : Measure (ℕ → Bool)).real (level (K false) n ∪ level (K true) n) =
      ∑ b ∈ live K n, weights ν n b := by
  let E (b : Fin n → Bool) := front n ⁻¹' {b}
  have eq : level (K false) n ∪ level (K true) n = ⋃ b ∈ live K n, E b := by
    ext x
    simp only [mem_union,mem_iUnion,E,mem_preimage,mem_singleton_iff,
      live,Finset.mem_filter,Finset.mem_univ,true_and,level,mem_ofPred_eq,Bool.exists_bool]
    exact ⟨fun e => ⟨_,e,rfl⟩,fun ⟨_,e,rfl⟩ => e⟩
  rw [eq]
  have dis : PairwiseDisjoint (↑(live K n)) E := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun x (e : front n x = a) (f : front n x = b) =>
      ne (e.symm.trans f)
  exact measureReal_biUnion_finset dis (fun b _ =>
    front_measurable n (measurableSet_singleton b))


theorem body_mass (ν : CantorLaw) (K : Bool → Mixed.Family) :
    Tendsto (fun n => ∑ b ∈ live K n, weights ν n b) atTop
      (𝓝 ((ν : Measure (ℕ → Bool)).real (body (K false) ∪ body (K true)))) := by
  let E (n : ℕ) := level (K false) n ∪ level (K true) n
  have he (n) : MeasurableSet (E n) :=
    ((level_clopen _ n).1.union (level_clopen _ n).1).measurableSet
  have anti : Antitone E := fun _ _ h => union_subset_union (level_anti _ h) (level_anti _ h)
  have t := tendsto_measure_iInter_atTop (μ := (ν : Measure (ℕ → Bool)))
    (fun n => (he n).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩
  rw [body_union]
  simp_rw [← level_mass]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp t

theorem Weighted.compact {A : Mixed.Family} {ν : CantorLaw} (w : Weighted M A (weights ν))
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : Bool → Mixed.Family, (∀ b, Closed M (L b)) ∧
      (∀ b, ∀ X ∈ L b, X ∈ A ↔ b = true) ∧
      1 - ε < (ν : Measure (ℕ → Bool)).real (body (L false) ∪ body (L true)) := by
  obtain ⟨L,hk,hs,est⟩ := w (ε / 2) (half_pos he)
  exact ⟨L,hk,hs,(sub_lt_sub_left (half_lt_self he) _).trans_le
    (ge_of_tendsto' (body_mass ν L) fun n => (est n).le)⟩

end Idempotent_Ultrafilters.Universe.Dyadic
