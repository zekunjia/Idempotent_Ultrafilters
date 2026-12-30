module

public import Idempotent_Ultrafilters.RelSignedArray

/-! # Arbitrary finite Boolean operations on internal sound tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set Words
open scoped Classical

variable {M : Set V} {F : Words.Family} {Y : Set ℕ}
  (h : TransitiveZF M) (int : Arrays.Internal M F)
  (tot : Arrays.Total M F) (co : Coherent F) (my : Y ∈ reals M)

include h int tot co my

theorem top_internal : SoundOn F (Arrays.mask univ) true Y := by
  intro b S os inf
  have ms : S ∈ reals M := by
    obtain ⟨I,s,r,rfl,_⟩ := os
    exact int.support h I s r
  let p : Reservoir M := ⟨_,inter_mem_reals h my ms,inf⟩
  have m := univ_real h
  obtain ⟨q,⟨I,s,r,e,⟨i,eq⟩,_⟩,le⟩ := tot.rich h (int.support h) _ m _ m _ m p
  have u := q.inf.sdiff (Reservoir.finite le)
  have qs : (q.val ∩ S).Infinite := by
    apply u.mono
    intro n hn
    exact ⟨hn.1,(show n ∈ Y ∩ S from by_contra fun l => hn.2 ⟨hn.1,l⟩).2⟩
  have a : Occurs F (Arrays.mask univ) (s.bit i) q.val := ⟨I,s,r,e,i,rfl,Or.inl eq.symm⟩
  rw [← co.compatible a os qs]
  exact ((s.adjacent (le_refl i)).mp (by rw [eq]; exact mem_univ _)).symm

/-- Soundness is closed under finite intersections. -/
theorem finite_all {ι : Type*} (P : ι → ℕ → Prop) (e : ι → Bool)
    (a : ∀ i, {n | P i n} ∈ reals M ∧ SoundOn F (Arrays.mask {n | P i n}) (e i) Y)
    (s : Set ι) (hs : s.Finite) :
    {n | ∀ i ∈ s, P i n} ∈ reals M ∧
    SoundOn F (Arrays.mask {n | ∀ i ∈ s, P i n}) (Decidable.decide (∀ i ∈ s, e i = true)) Y := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using And.intro (univ_real h) (top_internal h int tot co my)
  | @insert i s _ _ ih =>
    have m : {n | ∀ j ∈ insert i s, P j n} ∈ reals M := by
      suffices {n | ∀ j ∈ insert i s, P j n} = {n | P i n} ∩ {n | ∀ j ∈ s, P j n} from
        this.symm ▸ inter_mem_reals h (a i).1 ih.1
      ext n; simp
    refine ⟨m,infer_pair_internal h int tot co (a i).1 ih.1 my m (a i).2 ih.2 ?_⟩
    intro n u v
    simp only [mem_ofPred_eq,decide_eq_true_eq] at u v ⊢
    simp only [forall_mem_insert,u,v]

theorem finite_none {ι : Type*} (P : ι → ℕ → Prop) (e : ι → Bool)
    (a : ∀ i, {n | P i n} ∈ reals M ∧ SoundOn F (Arrays.mask {n | P i n}) (e i) Y)
    (s : Set ι) (hs : s.Finite) :
    {n | ¬ ∀ i ∈ s, P i n} ∈ reals M ∧
    SoundOn F (Arrays.mask {n | ¬ ∀ i ∈ s, P i n})
      (Decidable.decide (¬ ∀ i ∈ s, e i = true)) Y := by
  obtain ⟨m,z⟩ := finite_all h int tot co my P e a s hs
  have t := compl_mem_reals h m
  refine ⟨t,infer_pair_internal h int tot co m m my t z z ?_⟩
  intro n u _
  simp only [mem_ofPred_eq,decide_eq_true_eq] at u
  change (¬ ∀ i ∈ s, P i n) ↔ _
  rw [u,decide_eq_true_eq]

theorem boolean_internal {ι : Type*} [Finite ι] {A : ι → Set ℕ} {b : ι → Bool}
    (ma : ∀ i, A i ∈ reals M) (a : ∀ i, SoundOn F (Arrays.mask (A i)) (b i) Y)
    (op : (ι → Bool) → Bool) :
    let D := {n | op (fun i => Decidable.decide (n ∈ A i)) = true}
    D ∈ reals M ∧ SoundOn F (Arrays.mask D) (op b) Y := by
  let X (n : ℕ) (i : ι) := Decidable.decide (n ∈ A i)
  have lit (v : ι → Bool) (i : ι) : {n | X n i = v i} ∈ reals M ∧
      SoundOn F (Arrays.mask {n | X n i = v i}) (Decidable.decide (b i = v i)) Y := by
    cases e : v i with
    | true => simpa [X] using And.intro (ma i) (a i)
    | false =>
      have t := compl_mem_reals h (ma i)
      have u : {n | X n i = false} = (A i)ᶜ := by ext; simp [X]
      rw [u]
      refine ⟨t,infer_pair_internal h int tot co (ma i) (ma i) my t (a i) (a i) ?_⟩
      intro n z _
      simp [z]
  have avoid (v : ι → Bool) : {n | X n ≠ v} ∈ reals M ∧
      SoundOn F (Arrays.mask {n | X n ≠ v}) (Decidable.decide (b ≠ v)) Y := by
    simpa [funext_iff] using finite_none h int tot co my (fun i n => X n i = v i)
      (fun i => Decidable.decide (b i = v i)) (lit v) univ finite_univ
  have e (g : ι → Bool) : (¬ ∀ v ∈ {v | op v = true}, g ≠ v) ↔ op g = true := by
    simp
  have z := finite_none h int tot co my (fun v n => X n ≠ v)
    (fun v => Decidable.decide (b ≠ v)) avoid {v | op v = true} (Set.toFinite _)
  simp only [decide_eq_true_eq,e,Bool.decide_eq_true] at z
  exact z

end Idempotent_Ultrafilters.Universe.Rel.Profile
