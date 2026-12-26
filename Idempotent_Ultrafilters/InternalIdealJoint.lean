module

public import Idempotent_Ultrafilters.InternalIdealDecision

/-! # Synchronized endpoints for two positive sections -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Binary
open scoped Classical symmDiff

variable {M : Set V} {J : Mixed.Family} {A B C : Set ℕ}

structure Active (M : Set V) (J : Mixed.Family) (C A : Set ℕ) : Prop where
  mem : A ∈ reals M
  yes : Accept J C A
  next : ∀ s : ℕ, Decided J C (blockSection A s)

def hits (J : Mixed.Family) (C A : Set ℕ) := {s | Accept J C (blockSection A s)}

theorem hits_mem (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) (ma : A ∈ reals M) : hits J C A ∈ reals M := by
  have a : RealTerm M (fun _ : Env 1 => A) := Term.param ma
  have c : RealTerm M (fun _ : Env 1 => C) := Term.param mc
  exact (realAbstraction h (fun _ : Env 0 => fun s => Accept J C (blockSection A s))
    (accept_def h hj.internal c (block_term h a ((first M 0).num h)))).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem Active.hit (a : Active M J C A) (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) : Accept J C (hits J C A) :=
  hj.returns h a.mem mc a.yes a.next (hits_mem h hj mc a.mem) (fun _ => Iff.rfl)

theorem Active.inter (a : Active M J C A) (b : Active M J C B) (h : TransitiveZF M)
    (hj : EndpointIdeal M J) (mc : C ∈ reals M) : Active M J C (A ∩ B) := by
  refine ⟨inter_mem_reals h a.mem b.mem,a.yes.inter b.yes hj,fun s => ?_⟩
  have mb := block_real h (inter_mem_reals h a.mem b.mem) s
  have m := inter_mem_reals h (preimage_real h (high_mem h) mc) mb
  rcases a.next s with u|u
  · rcases b.next s with v|v
    · exact Or.inl ((u.inter v hj).enlarge h hj mc mb fun _ z => ⟨z.1.1,z.1.2,z.2.2⟩)
    · exact Or.inr (hj.downward _ m _ v fun _ z => ⟨z.1,z.2.1,z.2.2.2⟩)
  · exact Or.inr (hj.downward _ m _ u fun _ z => ⟨z.1,z.2.1,z.2.2.1⟩)

/-- A set of accepted words may be restricted to have its least bit
above any fixed bound. -/
theorem accept_tail (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) (k : ℕ) : Accept J C (low ⁻¹' {n | k ≤ n}) := by
  have m := tail_mem_reals h k
  have mf := (hj.finite _ (compl_mem_reals h m)).mpr
    ((finite_Iio k).subset fun _ e => Nat.lt_of_not_ge e)
  apply hj.downward _ (diff_real h (preimage_real h (high_mem h) mc)
    (preimage_real h (low_mem h) m)) _ (hj.union _ mf _ (hj.agree _ m))
  rintro n ⟨_,nl⟩
  by_cases nh : k ≤ high n
  · exact Or.inr (Set.mem_symmDiff.mpr (.inl ⟨nh,nl⟩))
  exact Or.inl nh

theorem Accept.at_zero (a : Accept J C A) (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) (ma : A ∈ reals M) : Accept J C (blockSection A 0) :=
  (a.inter (accept_tail h hj mc (high 0 + 1)) hj).enlarge h hj mc (block_real h ma 0)
    (fun _ z => ⟨z.2,by rw [Nat.add_zero]; exact z.1⟩)

theorem Active.section (a : Active M J C A) (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) {s : ℕ} (ns : s ≠ 0) (hs : s ∈ hits J C A) :
    Active M J C (blockSection A s) := by
  have m := block_real h a.mem s
  refine ⟨m,hs,fun t => ?_⟩
  by_cases nt : t = 0
  · subst t
    exact .inl ((show Accept J C (blockSection A s) from hs).at_zero h hj mc m)
  by_cases st : high s < low t
  · have ht := (split_add ns nt ((pow_dvd_iff nt).mpr st)).2
    have e : blockSection (blockSection A s) t = blockSection A (t+s) := by
      ext u
      simp only [blockSection,mem_ofPred_eq,ht,Nat.add_assoc]
      apply and_congr_right
      intro tu
      have nu : u ≠ 0 := by rintro rfl; simp [low] at tu
      rw [(split_add nt nu ((pow_dvd_iff nu).mpr tu)).1,and_iff_right st]
    rw [e]
    exact a.next _
  · right
    apply hj.downward _ (inter_mem_reals h (preimage_real h (high_mem h) mc)
      (block_real h m t)) _ hj.empty
    rintro u ⟨_,tu,su,_⟩
    have nu : u ≠ 0 := by rintro rfl; simp [low] at tu
    exact (st (by rwa [← (split_add nt nu ((pow_dvd_iff nu).mpr tu)).1])).elim

theorem active_max (h : TransitiveZF M) (hj : EndpointIdeal M J)
    (mc : C ∈ reals M) : Active M J C (high ⁻¹' C) := by
  have m := preimage_real h (high_mem h) mc
  have y : Accept J C (high ⁻¹' C) := by simpa [Accept] using hj.empty
  refine ⟨m,y,fun s => Or.inl ?_⟩
  by_cases ns : s = 0
  · subst s
    exact y.at_zero h hj mc m
  apply (y.inter (accept_tail h hj mc (high s+1)) hj).enlarge h hj mc (block_real h m s)
  rintro t ⟨ht,st⟩
  have nt : t ≠ 0 := by rintro rfl; simp [low] at st
  exact ⟨st,show high (t+s) ∈ C by rw [(split_add ns nt ((pow_dvd_iff nt).mpr st)).2]; exact ht⟩

theorem Active.joint (a : Active M J C A) (h : TransitiveZF M)
    (hj : EndpointIdeal M J) (mc : C ∈ reals M) (ci : C.Infinite) :
    ∃ l r : ℕ, l ≠ 0 ∧ r ≠ 0 ∧ low l = high r ∧ l ∈ A ∧ r ∈ A ∧
      Active M J C (blockSection A l) ∧ Active M J C (blockSection A r) := by
  let K := (A ∩ hits J C A) ∩ (low ⁻¹' {n | 1 ≤ n})
  have mk : K ∈ reals M := inter_mem_reals h (inter_mem_reals h a.mem
    (hits_mem h hj mc a.mem)) (preimage_real h (low_mem h) (tail_mem_reals h 1))
  have pos : Accept J C K := (a.yes.inter (a.hit h hj mc) hj).inter (accept_tail h hj mc 1) hj
  have nz (n) (hn : n ∈ K) : n ≠ 0 := by
    rintro rfl
    simpa [low] using hn.2
  by_contra bad
  have small : K ∈ J := by
    apply hj.downward _ mk _ (hj.agree _ (image_real h (low_mem h) mk))
    intro r hr
    apply Set.mem_symmDiff.mpr
    right
    refine ⟨⟨r,hr,rfl⟩,?_⟩
    rintro ⟨l,hl,e⟩
    exact bad ⟨l,r,nz l hl,nz r hr,e,hl.1.1,hr.1.1,a.section h hj mc (nz l hl) hl.1.2,
      a.section h hj mc (nz r hr) hr.1.2⟩
  apply ci
  apply (hj.finite _ mc).mp
  apply hj.downward _ (preimage_real h (high_mem h) mc) _ (hj.union _ small _ pos)
  exact fun _ hn => or_iff_not_imp_left.mpr fun nk => ⟨hn,nk⟩

end Idempotent_Ultrafilters.Universe.Arrays
