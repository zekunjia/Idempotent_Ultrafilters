module

public import Idempotent_Ultrafilters.RawPush
public import Idempotent_Ultrafilters.UniverseEnlarge
public import Idempotent_Ultrafilters.UniverseFusion

/-!
# Simultaneous decisions for block sections

A positive intersection with an endpoint cylinder contains another
infinite cylinder modulo the ideal. These one-step refinements are
definable, and the decisions persist under almost inclusion. Internal
fusion therefore decides every section on one generic reservoir.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set Idempotent_Ultrafilters.Binary

variable {M : Set V}

theorem block_term (h : TransitiveZF M) {k : ℕ} {a : Env k → Set ℕ} {i : Env k → ℕ}
    (ha : RealTerm M a) (hi : Number M i) :
    RealTerm M fun v => blockSection (a v) (i v) := by
  have t := (first M k).num h
  apply realAbstraction h (fun v n => high (i v) < low n ∧ n + i v ∈ a v)
  exact (((high_number h hi.lift).mem (low_number h t)).congr fun _ _ => nat_mem).and
    (FilterTest.digit (plus h t hi.lift) ha.weaken)

theorem block_real (h : TransitiveZF M) {A : Set ℕ} (ha : A ∈ reals M) (s : ℕ) :
    blockSection A s ∈ reals M := by
  have a : RealTerm M (fun _ : Env 0 => A) := Term.param ha
  have i : Number M (fun _ : Env 0 => s) := Term.param (nat_mem_model h s)
  exact (block_term h a i).closed Fin.elim0 (fun i => Fin.elim0 i)

namespace EndpointIdeal

variable {J : Mixed.Family} {A B C : Set ℕ}

theorem decide (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (ha : A ∈ reals M) (hb : B ∈ reals M) (hi : B.Infinite) :
    ∃ C ∈ reals M, C.Infinite ∧ (C \ B).Finite ∧
      ((high ⁻¹' C) \ A ∈ J ∨ (high ⁻¹' C) ∩ A ∈ J) := by
  by_cases k : (high ⁻¹' B) ∩ A ∈ J
  · exact ⟨B,hb,hi,by simp,Or.inr k⟩
  obtain ⟨C,hc,ci,ck⟩ := hj.basis _ (inter_mem_reals h (preimage_real h (high_mem h) hb) ha) k
  have cb := diff_real h hc hb
  have cy := preimage_real h (high_mem h) hc
  refine ⟨C,hc,ci,(hj.finite _ cb).mp ?_,Or.inl ?_⟩
  · exact hj.downward _ (preimage_real h (high_mem h) cb) _ ck
      fun _ ht => ⟨ht.1,fun he => ht.2 he.1⟩
  · exact hj.downward _ (diff_real h cy ha) _ ck fun _ ht => ⟨ht.1,fun he => ht.2 he.2⟩

theorem decide_mono (hj : EndpointIdeal M J) (h : TransitiveZF M)
    (ha : A ∈ reals M) (hb : B ∈ reals M) (hc : C ∈ reals M) (f : (C \ B).Finite)
    (d : (high ⁻¹' B) \ A ∈ J ∨ (high ⁻¹' B) ∩ A ∈ J) :
    (high ⁻¹' C) \ A ∈ J ∨ (high ⁻¹' C) ∩ A ∈ J := by
  have e := (hj.finite _ (diff_real h hc hb)).mpr f
  have cy := preimage_real h (high_mem h) hc
  rcases d with k|k
  · left
    apply hj.downward _ (diff_real h cy ha) _ (hj.union _ k _ e)
    rintro i ⟨ic,ia⟩
    by_cases ib : high i ∈ B
    · exact Or.inl ⟨ib,ia⟩
    exact Or.inr ⟨ic,ib⟩
  · right
    apply hj.downward _ (inter_mem_reals h cy ha) _ (hj.union _ k _ e)
    rintro i ⟨ic,ia⟩
    by_cases ib : high i ∈ B
    · exact Or.inl ⟨ib,ia⟩
    exact Or.inr ⟨ic,ib⟩

theorem decide_sections (hj : EndpointIdeal M J) (h : TransitiveZF M) (hc : DependentChoice M)
    (ha : A ∈ reals M) {G : Set (Reservoir M)} (hg : Generic G) :
    ∃ C ∈ genericFamily G, ∀ s : ℕ,
      (high ⁻¹' C) \ blockSection A s ∈ J ∨ (high ⁻¹' C) ∩ blockSection A s ∈ J := by
  let P (s : ℕ) (C : Set ℕ) :=
    (high ⁻¹' C) \ blockSection A s ∈ J ∨ (high ⁻¹' C) ∩ blockSection A s ∈ J
  have hp : Definable M (fun v : Env 2 => P (num (v 0)) (asReal (v 1))) := by
    have a : RealTerm M (fun _ : Env 2 => A) := Term.param ha
    have t := block_term h a ((first M 1).num h)
    have c := preimage_term h (high_mem h) ((Term.var M (1 : Fin 2)).toReal h)
    have j := Term.param (n := 2) hj.internal
    exact (((diffReal h c t).mem j).congr fun _ _ => mem_family).or
      (((interReal h c t).mem j).congr fun _ _ => mem_family)
  have dense (p : Reservoir M) : ∃ q ≤ p, ∀ n, P n q.val := by
    obtain ⟨s,hs,he,hi,hd,hp'⟩ := fusion h hc (P := P) hp
      (fun n _ hb => hj.decide h (block_real h ha n) hb) p.mem p.inf
    obtain ⟨C,hm,hj',hf⟩ := diagonal h hs hi hd
    have hr (n : ℕ) : s n ∈ reals M :=
      h.transitive (Fusion.range_mem h hs) (ZFSet.mem_range.mpr ⟨n,rfl⟩)
    have cp := hf 0
    rw [he] at cp
    exact ⟨⟨C,hm,hj'⟩,cp,fun n => hj.decide_mono h (block_real h ha n) (hr _) hm
      (hf (n+1)) (hp' n)⟩
  have hu : Definable M (fun v : Env 1 => ∀ n, P n (asReal (v 0))) :=
    allNat h _ hp
  obtain ⟨p,hp',e⟩ := hg.hit h (fun C => ∀ n, P n C) hu dense
  exact ⟨p.val,⟨p,hp',rfl⟩,e⟩

end EndpointIdeal

end Idempotent_Ultrafilters.Universe
