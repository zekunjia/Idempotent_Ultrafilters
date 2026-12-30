module

public import Idempotent_Ultrafilters.IdealExtraObstruction
public import Idempotent_Ultrafilters.SoundBits
public import Idempotent_Ultrafilters.UniverseAlgebra

/-! # Two-premise consequences and symmetric differences for signed internal tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

open Words Analytic
open scoped symmDiff Classical

variable {M : Set V} {F : Words.Family} {K : Bool → V}
  {A B D R S X Y : Set ℕ} {b c : Bool}

private theorem occurs_mem (h : TransitiveZF M) (int : Arrays.Internal M F)
    {P : Mask} (e : Occurs F P b X) : X ∈ reals M := by
  obtain ⟨I,s,r,rfl,_⟩ := e
  exact int.support h I s r

theorem infer_pair_internal {e : Bool} (h : TransitiveZF M) (int : Arrays.Internal M F)
    (tot : Arrays.Total M F) (co : Coherent F)
    (ma : A ∈ reals M) (mb : B ∈ reals M) (my : Y ∈ reals M)
    (md : D ∈ reals M) (a : SoundOn F (Arrays.mask A) b Y) (d : SoundOn F (Arrays.mask B) c Y)
    (step : ∀ n, (n ∈ A ↔ b = true) → (n ∈ B ↔ c = true) → (n ∈ D ↔ e = true)) :
    SoundOn F (Arrays.mask D) e Y := by
  intro bit S os inf
  let p : Reservoir M := ⟨_,inter_mem_reals h my (occurs_mem h int os),inf⟩
  obtain ⟨q,⟨I,s,r,eq,⟨i,ei⟩,⟨j,ej⟩,⟨k,ek⟩⟩,le⟩ :=
    tot.rich h (int.support h) _ ma _ mb _ md p
  have e := q.inf.sdiff (Reservoir.finite le)
  have inside {n} (hn : n ∈ q.val \ (q.val \ p.val)) : n ∈ Y ∩ S :=
    by_contra fun l => hn.2 ⟨hn.1,l⟩
  have yq : (Y ∩ q.val).Infinite := e.mono fun _ hn => ⟨(inside hn).1,hn.1⟩
  have qs : (q.val ∩ S).Infinite := e.mono fun _ hn => ⟨And.left hn,(inside hn).2⟩
  have u (n) : Occurs F (I.test n) (s.bit n) q.val := ⟨I,s,r,eq,n,rfl,Or.inl rfl⟩
  have t := u k
  rw [ek] at t
  rw [← co.compatible t os qs]
  symm
  have aa := a _ _ (ei ▸ u i) yq
  have bb := d _ _ (ej ▸ u j) yq
  let n := i+j+k
  have w (l : ℕ) (hl : l ≤ n) : s.bit l = Decidable.decide (s.w n (n+1) ∈ I.test l) :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (s.adjacent hl).symm)
  rw [w k (by unfold n; omega),ek]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  apply step (encode (s.w n (n+1)))
  · rw [aa,w i (by unfold n; omega),ei,decide_eq_true_eq]
    rfl
  · rw [bb,w j (by unfold n; omega),ej,decide_eq_true_eq]
    rfl

theorem xor_internal (h : TransitiveZF M) (int : Arrays.Internal M F)
    (tot : Arrays.Total M F) (co : Coherent F)
    (ma : A ∈ reals M) (mb : B ∈ reals M) (my : Y ∈ reals M)
    (a : SoundOn F (Arrays.mask A) b Y) (d : SoundOn F (Arrays.mask B) c Y) :
    SoundOn F (Arrays.mask (A ∆ B)) (b ^^ c) Y := by
  apply infer_pair_internal h int tot co ma mb my (symm_real h ma mb) a d
  intro n ha hb
  simp only [Set.mem_symmDiff,ha,hb]
  cases b <;> cases c <;> decide

end Idempotent_Ultrafilters.Universe.Rel.Profile
