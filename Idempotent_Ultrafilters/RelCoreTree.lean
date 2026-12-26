module

public import Idempotent_Ultrafilters.RelCoreTreeBase
public import Idempotent_Ultrafilters.RelTrackReflect

/-!
# Internal profile cores and their external closures

A prescribed finite prefix of an external branch can be retained during
path reflection. Internal branches consequently give the full external
branch space upon taking closure.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

variable {M : Set V} {T : V} {A R : Set ℕ}

/-- Reflect one branch, preserving the specified prefix, even when
neither complete input real belongs to the model. -/
theorem reflect_core (h : TransitiveZF M) (hc : InternalChoice M) (wt : T ∈ M)
    (e : Branch T A R) (k : ℕ) :
    ∃ B ∈ reals M, ∃ S ∈ reals M, Branch T B S ∧ coreNode B S k = coreNode A R k := by
  let Q (n : ℕ) (z : ℕ → ℕ) :=
    coreNode (bits z 0) (bits z 1) k = coreNode A R k ∧
      ∀ i ≤ n, coreNode (bits z 0) (bits z 1) i ∈ T
  have d : ∀ {l : ℕ} {n : Env l → ℕ} {g : Env l → Set ℕ}, Number M n → RealTerm M g →
      Definable M fun v => Q (n v) (Recovery.decode (g v)) := by
    intro l n g hn hg
    have t := track_term h hg
    have j : Number M (fun _ : Env l => k) := Term.param (nat_mem_model h k)
    apply ((coreNode_term h (t 0) (t 1) j).eq (Term.param (h.transitive wt (e k)))).and
    apply allNat h
    have i := (first M l).num h
    exact (Diagonal.le i hn.lift).imp
      ((coreNode_term h (t 0).weaken (t 1).weaken i).mem (Term.param wt))
  have initial (n : ℕ) : ∃ w, MapCode M w ∧
      (∀ i < n, w i = packed A R ∅ ∅ id i) ∧ Q n w := by
    let B := A ∩ Iio (n+k)
    let S := R ∩ Iio (n+k)
    have mb : B ∈ reals M := Two.finite_real h ((finite_Iio _).subset inter_subset_right)
    have ms : S ∈ reals M := Two.finite_real h ((finite_Iio _).subset inter_subset_right)
    have mid : Unary M id := fun i => i
    have pair (i) (hi : i < n+k) : (i ∈ B ↔ i ∈ A) ∧ (i ∈ S ↔ i ∈ R) :=
      ⟨and_iff_left hi,and_iff_left hi⟩
    have eq (j) (hj : j ≤ n+k) : coreNode B S j = coreNode A R j :=
      coreNode_eq.mpr fun i hi => pair i (hi.trans_le hj)
    refine ⟨_,packed_mem h mb ms (empty_real h) (empty_real h) (mid.graph_mem h),
      packed_agree ?_,?_⟩
    · intro i hi
      have a := pair i (hi.trans_le (Nat.le_add_right n k))
      exact ⟨a.1,a.2,Iff.rfl,Iff.rfl,rfl⟩
    · simp only [Q,bits_packed_zero,bits_packed_one]
      exact ⟨eq k (Nat.le_add_left _ _),fun i hi =>
        by rw [eq i (hi.trans (Nat.le_add_right _ _))]; exact e i⟩
  obtain ⟨w,mw,hw⟩ := reflect_track_exact h hc d initial
  have step (n : ℕ) : ∃ u, coreNode (bits w 0) (bits w 1) n =
      coreNode (bits u 0) (bits u 1) n ∧ Q n u := by
    obtain ⟨l,hl⟩ := (((finite_Iio n).image (Bases.cell 0)).union
      ((finite_Iio n).image (Bases.cell 1))).bddAbove
    obtain ⟨u,_,eu,eq,hu⟩ := hw (n+l+1)
    refine ⟨u,coreNode_eq.mpr ?_,eq,fun i hi => hu i (by omega)⟩
    intro i hi
    have a := eu (Bases.cell 0 i) (by
      have : Bases.cell 0 i ≤ l := hl (.inl ⟨i,hi,rfl⟩)
      omega)
    have b := eu (Bases.cell 1 i) (by
      have : Bases.cell 1 i ≤ l := hl (.inr ⟨i,hi,rfl⟩)
      omega)
    simp only [bits,mem_ofPred_eq,a,b,and_self]
  refine ⟨_,track_mem h mw 0,_,track_mem h mw 1,?_,?_⟩
  · intro n
    obtain ⟨u,eq,_,hu⟩ := step n
    rw [eq]
    exact hu n le_rfl
  · obtain ⟨u,eq,hu,_⟩ := step k
    exact eq.trans hu

theorem core_tree (h : TransitiveZF M) (hc : InternalChoice M) {T : Bool → V}
    (wt : ∀ b, T b ∈ M) :
    ∃ L : Bool → V, (∀ b, L b ∈ M) ∧ (∀ b, Closed M L b) ∧
      (∀ b, ∀ A ∈ reals M, ∀ R ∈ reals M, RelWitness L b A R ↔ Branch (T b) A R) ∧
      ∀ b A R, Adherent M L b A R ↔ Branch (T b) A R := by
  choose L wl el using fun b => Pure.stem_table h (branch_def h (wt b))
  have extBranch (b : Bool) (A R : Set ℕ) (e : Adherent M L b A R) : Branch (T b) A R := by
    intro k
    obtain ⟨B,mb,S,ms,eb,eq⟩ := e k
    rw [← coreNode_eq.mpr eq]
    exact (el b _ mb _ ms).mp eb k
  refine ⟨L,wl,fun b A ma R mr e => (el b A ma R mr).mpr (extBranch b A R e),
    el,fun b A R => ⟨extBranch b A R,?_⟩⟩
  intro e k
  obtain ⟨B,mb,S,ms,br,eq⟩ := reflect_core h hc (wt b) e k
  exact ⟨B,mb,S,ms,(el b _ mb _ ms).mpr br,coreNode_eq.mp eq⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile
