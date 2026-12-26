module

public import Idempotent_Ultrafilters.RamseyDomain
public import Idempotent_Ultrafilters.UniverseBand
public import Idempotent_Ultrafilters.UniverseBoundaries

/-!
# A Ramsey domain has no internal free ultrafilter

Color a set according to whether its even-count prefixes form a member
of a proposed ultrafilter. Removing any one point interchanges the two
parities on a tail, contradicting homogeneity on every infinite cone.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RamseyDomain

open ForcingName Set

variable {M : Set V} {U : Mixed.Family}

private def evenPrefixes (A : Set ℕ) : Set ℕ := {n | 2 ∣ (A ∩ Iio n).ncard}

private theorem prefixes_term (h : TransitiveZF M) {k : ℕ} {a : Env k → Set ℕ}
    (ha : RealTerm M a) : RealTerm M fun v => evenPrefixes (a v) := by
  have t : Number M (fun _ : Env (k+1) => 2) := Term.param (nat_mem_model h 2)
  exact realAbstraction h (fun v n => 2 ∣ (a v ∩ Iio n).ncard)
    (divides_def h t (count_below h ha.weaken ((first M k).num h)))

private theorem prefixes_mem (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M) :
    evenPrefixes A ∈ reals M := by
  have a : RealTerm M (fun _ : Env 0 => A) := Term.param ha
  exact (prefixes_term h a).closed Fin.elim0 (fun i => Fin.elim0 i)

private theorem point_real (h : TransitiveZF M) (i : ℕ) : {i} ∈ reals M := by
  have e : {m : ℕ | i ≤ m} \ {m | i+1 ≤ m} = {i} := by
    ext m
    simp only [mem_sdiff,mem_ofPred_eq,mem_singleton_iff]
    omega
  rw [← e]
  exact diff_real h (tail_mem_reals h i) (tail_mem_reals h (i+1))

private theorem tails (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) U)
    (i : ℕ) : {m | i ≤ m} ∈ U := by
  induction i with
  | zero => simpa using hu.univ
  | succ i ih =>
    have hi := (hu.either _ (point_real h i)).resolve_left (hu.free i)
    apply hu.upward (hu.inter ih hi) (tail_mem_reals h _)
    rintro m ⟨hm,he⟩
    exact (show i ≤ m from hm).lt_of_ne (Ne.symm (show m ≠ i from he))

private theorem flip {B : Set ℕ} {i n : ℕ} (hi : i ∈ B) (hin : i < n) :
    n ∈ evenPrefixes (B \ {i}) ↔ n ∉ evenPrefixes B := by
  have e : B ∩ Iio n = insert i ((B \ {i}) ∩ Iio n) := by
    ext m
    simp only [mem_inter_iff,mem_Iio,mem_insert_iff,mem_sdiff,mem_singleton_iff]
    grind
  change 2 ∣ ((B \ {i}) ∩ Iio n).ncard ↔ ¬ 2 ∣ (B ∩ Iio n).ncard
  rw [e,ncard_insert_of_notMem (by simp : i ∉ (B \ {i}) ∩ Iio n)
    ((finite_Iio _).subset inter_subset_right)]
  omega

theorem no_free (hr : RamseyDomain M) (h : TransitiveZF M) : ¬ HasFree M := by
  rintro ⟨U,hm,hu⟩
  let X := {A ∈ reals M | evenPrefixes A ∈ U}
  have hx : family X ∈ M := by
    apply byRule h (fun A => evenPrefixes A ∈ U)
    exact ((prefixes_term h ((first M 0).toReal h)).mem (Term.param hm)).congr
      fun _ _ => mem_family
  obtain ⟨B,hb,_,hi,hom⟩ := hr X hx _ (univ_real h) infinite_univ
  obtain ⟨i,hib⟩ := hi.nonempty
  have he := diff_real h hb (point_real h i)
  have eq : evenPrefixes (B \ {i}) ∈ U ↔ evenPrefixes B ∈ U :=
    (and_iff_right he).symm.trans ((hom _ he sdiff_subset (hi.sdiff (finite_singleton i))).trans
      (and_iff_right hb))
  have ht := tails h hu (i+1)
  rcases hu.either _ (prefixes_mem h hb) with hp | hp
  · obtain ⟨n,hn,hn'⟩ := free_disjoint hu ht (hu.inter (eq.mpr hp) hp)
    exact (flip hib hn).mp hn'.1 hn'.2
  · have hp' := (hu.either _ (prefixes_mem h he)).resolve_left fun d =>
      hu.empty (by simpa using hu.inter (eq.mp d) hp)
    obtain ⟨n,hn,hn'⟩ := free_disjoint hu ht (hu.inter hp' hp)
    exact hn'.1 ((flip hib hn).mpr hn'.2)

theorem no_definable_free (hr : RamseyDomain M) (h : TransitiveZF M)
    {W : Mixed.Family} (hw : family W ∈ M) (hu : Mixed.FreeOn (reals M) U) :
    ¬ Mixed.DefinableOn (reals M) W U :=
  fun hd => hr.no_free h ⟨U,comprehension h hw hd,hu⟩

theorem no_idempotent (hr : RamseyDomain M) (h : TransitiveZF M) :
    ¬ HasIdempotent M :=
  fun ⟨U,hm,hf,_⟩ => hr.no_free h ⟨U,hm,hf⟩

theorem no_order (hr : RamseyDomain M) (h : TransitiveZF M) (hc : Cover M) :
    ¬ RealChoice M ∧ ¬ OrdersReals M :=
  hc.no_order h (hr.no_idempotent h)

end Idempotent_Ultrafilters.Universe.RamseyDomain
