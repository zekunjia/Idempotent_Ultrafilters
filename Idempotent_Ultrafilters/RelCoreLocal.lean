module

public import Idempotent_Ultrafilters.RelCoreProject
public import Idempotent_Ultrafilters.RelTrackReflect

/-!
# Projecting countably many finite constraints

The bounds on which bits are inspected need not form a sequence in the
model. They are used externally to approximate a solution by finite
tracks and to check all the constraints on the reflected branch.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

def LocalTest (M : Set V) (Q : ℕ → Set ℕ → Set ℕ → Set ℕ → Prop) : Prop :=
  ∀ {l : ℕ} {n : Env l → ℕ} {a r u : Env l → Set ℕ}, Number M n → RealTerm M a →
    RealTerm M r → RealTerm M u → Definable M fun v => Q (n v) (a v) (r v) (u v)

def FiniteTest (Q : ℕ → Set ℕ → Set ℕ → Set ℕ → Prop) : Prop :=
  ∀ n, ∃ k : ℕ, ∀ A R U B S W,
    (∀ i < k, (i ∈ B ↔ i ∈ A) ∧ (i ∈ S ↔ i ∈ R) ∧ (i ∈ W ↔ i ∈ U)) →
      (Q n B S W ↔ Q n A R U)

variable {M : Set V} {Q : ℕ → Set ℕ → Set ℕ → Set ℕ → Prop}

private theorem fixed_prefix (h : TransitiveZF M) (A R : Set ℕ) (k : ℕ) :
    coreNode A R k ∈ M := by
  have w (X : Set ℕ) : RealTerm M (fun _ : Env 0 => X ∩ Iio k) :=
    Term.param (Two.finite_real h ((finite_Iio k).subset inter_subset_right))
  have eq : coreNode (A ∩ Iio k) (R ∩ Iio k) k = coreNode A R k :=
    coreNode_eq.mpr fun _ hi => ⟨and_iff_left hi,and_iff_left hi⟩
  rw [← eq]
  exact (coreNode_term h (w A) (w R) (n := fun _ => k)
    (Term.param (nat_mem_model h k))).closed Fin.elim0 (fun i => Fin.elim0 i)

/-- A solution, possibly external, can be replaced by internal solutions
matching it on any prescribed finite initial segment. -/
theorem local_approximation (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : LocalTest M Q) (hf : FiniteTest Q) {A R U : Set ℕ} (e : ∀ n, Q n A R U) :
    Approximated M (fun B S W => ∀ n, Q n B S W) A R U := by
  intro k
  let D (n : ℕ) (z : ℕ → ℕ) :=
    coreNode (bits z 0) (bits z 1) k = coreNode A R k ∧
      coreNode (bits z 0) (bits z 2) k = coreNode A U k ∧
      ∀ i ≤ n, Q i (bits z 0) (bits z 1) (bits z 2)
  have dd : ∀ {l : ℕ} {n : Env l → ℕ} {g : Env l → Set ℕ}, Number M n → RealTerm M g →
      Definable M fun v => D (n v) (Recovery.decode (g v)) := by
    intro l n g hn hg
    have t := track_term h hg
    have j : Number M (fun _ : Env l => k) := Term.param (nat_mem_model h k)
    apply ((coreNode_term h (t 0) (t 1) j).eq (Term.param (fixed_prefix h A R k))).and
    apply ((coreNode_term h (t 0) (t 2) j).eq (Term.param (fixed_prefix h A U k))).and
    apply allNat h
    have i := (first M l).num h
    exact (Diagonal.le i hn.lift).imp (hd i (t 0).weaken (t 1).weaken (t 2).weaken)
  choose b hb using hf
  have initial (n : ℕ) : ∃ w, MapCode M w ∧
      (∀ i < n, w i = packed A R U ∅ id i) ∧ D n w := by
    obtain ⟨r,hr⟩ := ((finite_Iic n).image b).bddAbove
    let m := n+k+r
    have tr (X : Set ℕ) : X ∩ Iio m ∈ reals M :=
      Two.finite_real h ((finite_Iio _).subset inter_subset_right)
    have eq (X : Set ℕ) (i) (hi : i < m) : i ∈ X ∩ Iio m ↔ i ∈ X := and_iff_left hi
    have mid : Unary M id := fun i => i
    refine ⟨_,packed_mem h (tr A) (tr R) (tr U) (empty_real h) (mid.graph_mem h),
      packed_agree ?_,?_⟩
    · intro i hi
      have p : i < m := by unfold m; omega
      exact ⟨eq A i p,eq R i p,eq U i p,Iff.rfl,rfl⟩
    · simp only [D,bits_packed_zero,bits_packed_one,bits_packed_two]
      have small : k ≤ m := by unfold m; omega
      refine ⟨coreNode_eq.mpr fun i hi => ⟨eq A i (hi.trans_le small),eq R i (hi.trans_le small)⟩,
        coreNode_eq.mpr fun i hi => ⟨eq A i (hi.trans_le small),eq U i (hi.trans_le small)⟩,?_⟩
      intro i hi
      apply (hb i A R U _ _ _ ?_).mpr (e i)
      intro j hj
      have bound : b i ≤ r := hr ⟨i,hi,rfl⟩
      have p : j < m := by unfold m; omega
      exact ⟨eq A j p,eq R j p,eq U j p⟩
  obtain ⟨w,mw,dw⟩ := reflect_track_exact h hc dd initial
  have step (n m : ℕ) : ∃ z, D n z ∧ ∀ t ≤ 2, ∀ i < m, i ∈ bits z t ↔ i ∈ bits w t := by
    obtain ⟨l,hl⟩ := (((finite_Iic 2).prod (finite_Iio m)).image
      (fun p => Bases.cell p.1 p.2)).bddAbove
    obtain ⟨z,_,ez,q,s,d⟩ := dw (n+l+1)
    refine ⟨z,⟨q,s,fun i hi => d i (by omega)⟩,?_⟩
    intro t ht i hi
    have bound : Bases.cell t i ≤ l := hl ⟨(t,i),⟨ht,hi⟩,rfl⟩
    simp only [bits, mem_ofPred_eq, ez (Bases.cell t i) (by omega)]
  refine ⟨_,track_mem h mw 0,_,track_mem h mw 1,_,track_mem h mw 2,?_,?_⟩
  · intro n
    obtain ⟨z,⟨_,_,d⟩,eq⟩ := step n (b n)
    exact (hb n _ _ _ _ _ _ fun i hi =>
      ⟨eq 0 (by decide) i hi,eq 1 (by decide) i hi,eq 2 le_rfl i hi⟩).mp (d n le_rfl)
  · obtain ⟨z,⟨p,q,_⟩,eq⟩ := step 0 k
    intro i hi
    have a := coreNode_eq.mp p i hi
    have b' := coreNode_eq.mp q i hi
    exact ⟨(eq 0 (by decide) i hi).symm.trans a.1,(eq 1 (by decide) i hi).symm.trans a.2,
      (eq 2 le_rfl i hi).symm.trans b'.2⟩

/-- A single ground-model tree codes the internal projection and contains
every external solution in its branch space. -/
theorem local_tree (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : LocalTest M Q) (hf : FiniteTest Q) :
    ∃ T ∈ M, (∀ A ∈ reals M, ∀ R ∈ reals M, Branch T A R ↔ ∃ U ∈ reals M, ∀ n, Q n A R U) ∧
      ∀ A R U, (∀ n, Q n A R U) → Branch T A R := by
  have d : TripleTest M (fun A R U => ∀ n, Q n A R U) := by
    intro l a r u ha hr hu
    apply allNat h
    exact hd ((first M l).num h) ha.weaken hr.weaken hu.weaken
  have cl (A R U : Set ℕ) (ap : Approximated M (fun B S W => ∀ n, Q n B S W) A R U) :
      ∀ n, Q n A R U := by
    intro n
    obtain ⟨k,b⟩ := hf n
    obtain ⟨B,_,S,_,W,_,e,eq⟩ := ap k
    exact (b _ _ _ _ _ _ eq).mp (e n)
  obtain ⟨T,wt,et,ext⟩ := project_tree h hc d (fun A _ R _ U _ => cl A R U)
  exact ⟨T,wt,et,fun A R U e => ext A R U (local_approximation h hc hd hf e)⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile
