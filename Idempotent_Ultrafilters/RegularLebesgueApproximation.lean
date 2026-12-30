module

public import Idempotent_Ultrafilters.RegularLebesgueFair

/-! # Compact inside, open outside

The finite-prefix test is equivalent to approximation by internal
closed families with small *actual* fair-coin gap. The lower compact
set and upper open set are taken in the whole ambient Cantor space.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set MeasureTheory

variable {M : Set V} {A : Mixed.Family}

def CompactOpen (M : Set V) (A : Mixed.Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Bool → Mixed.Family, (∀ b, Closed M (K b)) ∧
    (∀ b, ∀ X ∈ K b, X ∈ A ↔ b = true) ∧
    IsCompact (body (K true)) ∧ IsOpen (body (K false))ᶜ ∧
    body (K true) ⊆ (body (K false))ᶜ ∧
    coin.real ((body (K false))ᶜ \ body (K true)) < ε

private theorem gap (K : Bool → Mixed.Family) :
    coin.real ((body (K false))ᶜ \ body (K true)) =
      1 - coin.real (body (K false) ∪ body (K true)) := by
  rw [← probReal_compl_eq_one_sub ((body_compact _).union (body_compact _)).measurableSet,
    compl_union,sdiff_eq]

private theorem below (K : Bool → Mixed.Family) (n : ℕ) :
    coin.real (body (K false) ∪ body (K true)) ≤ density K n := by
  have l := level_mass Law.fair K n
  rw [weights_fair] at l
  have d : coin.real (level (K false) n ∪ level (K true) n) = density K n := by
    simpa only [uniform,Finset.sum_const,nsmul_eq_mul,mul_one_div,density] using l
  rw [← d,body_union]
  exact measureReal_mono (iInter_subset _ n)

theorem compact_open_iff (h : TransitiveZF M) (dc : DependentChoice M)
    (ma : family A ∈ M) : Regular M A ↔ CompactOpen M A := by
  constructor
  · intro r ε he
    obtain ⟨j,hj⟩ := (Mass.tendsto_frac_one.eventually (gt_mem_nhds he)).exists
    obtain ⟨s,ms,e⟩ := obtain_sequence h dc ma r
    have m : s j ∈ M := (Diagonal.term h ms (a := fun _ : Env 0 => j)
      (Term.param (nat_mem_model h j))).closed Fin.elim0 (fun i => Fin.elim0 i)
    have o := opposite h dc m m ((e j).1 true) ((e j).1 false)
    refine ⟨side M (s j),fun b => ((e j).1 b).closed h m,fun b _ u => ((e j).1 b).sign u,
      body_compact _,(body_compact _).isClosed.isOpen_compl,
      fun _ u v => disjoint_left.mp o u v,?_⟩
    have a := (bound (e j)).trans_lt hj
    rwa [uncovered,core,core,compl_union,← sdiff_eq] at a
  · intro r ε he
    obtain ⟨K,c,t,_,_,_,d⟩ := r ε he
    rw [gap] at d
    exact ⟨K,c,t,fun n => (sub_lt_comm.mp d).trans_le (below K n)⟩

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
