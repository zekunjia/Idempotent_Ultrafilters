module

public import Idempotent_Ultrafilters.RamseyChain
public import Idempotent_Ultrafilters.UniverseTwoStep

/-!
# Internal fusion over finite stems

For a definable family of downward-closed dense sets of reservoirs,
make a single internal sequence of reservoirs. Each successive reservoir
satisfies the requirements for all subsets of the interval up to the
previous minimum. The set of minima has the desired tail property.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set Ramp

variable {M : Set V}

private def StemStep (M : Set V) (Q : Set ℕ → Set ℕ → Prop) (A B : Set ℕ) : Prop :=
  ∃ n, MinAt A n ∧ B ⊆ A ∧ (∀ j ∈ B, n < j) ∧
    ∀ s ∈ reals M, (∀ j ∈ s, j ≤ n) → Q s B

private theorem stem_step_def (h : TransitiveZF M) (Q : Set ℕ → Set ℕ → Prop)
    (hd : ∀ {k} {a b : Env k → Set ℕ}, RealTerm M a → RealTerm M b →
      Definable M (fun v => Q (a v) (b v)))
    {k : ℕ} {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => StemStep M Q (a v) (b v)) := by
  unfold StemStep
  apply exNat h
  have n := (first M k).num h
  refine (least h ha.weaken n).and ((subsetReal h hb.weaken ha.weaken).and (Definable.and ?_ ?_))
  · apply allNat h
    have j := (first M (k+1)).num h
    exact (FilterTest.digit j hb.weaken.weaken).imp ((n.lift.mem j).congr fun _ _ => nat_mem)
  · apply FilterTest.forallReal h
    have s := (first M (k+1)).toReal h
    refine Definable.imp ?_ (hd s hb.weaken.weaken)
    apply allNat h
    have j := (first M (k+2)).num h
    exact (FilterTest.digit j s.weaken).imp (Diagonal.le j n.lift.lift)

theorem stem_fusion (h : TransitiveZF M) (hc : DependentChoice M)
    (Q : Set ℕ → Set ℕ → Prop)
    (hd : ∀ {k} {a b : Env k → Set ℕ}, RealTerm M a → RealTerm M b →
      Definable M (fun v => Q (a v) (b v)))
    (mono : ∀ s ∈ reals M, s.Finite → ∀ B ∈ reals M, B.Infinite → Q s B →
      ∀ C ∈ reals M, C ⊆ B → C.Infinite → Q s C)
    (dense : ∀ s ∈ reals M, s.Finite → ∀ B ∈ reals M, B.Infinite →
      ∃ C ∈ reals M, C ⊆ B ∧ C.Infinite ∧ Q s C)
    {A : Set ℕ} (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ Z ∈ reals M, Z ⊆ A ∧ Z.Infinite ∧ ∀ s : Set ℕ, s.Finite → s ⊆ Z →
      ∃ B ∈ reals M, B.Infinite ∧ Q s B ∧ ∀ j ∈ Z, (∀ i ∈ s, i < j) → j ∈ B := by
  have many (B : Set ℕ) (hb : B ∈ reals M) (bi : B.Infinite)
      (L : Set (Set ℕ)) (hl : L.Finite) (fin : ∀ s ∈ L, s.Finite) :
      ∃ C ∈ reals M, C ⊆ B ∧ C.Infinite ∧ ∀ s ∈ L, Q s C := by
    induction L, hl using Set.Finite.induction_on with
    | empty => exact ⟨B,hb,Subset.rfl,bi,by simp⟩
    | @insert s L _ _ ih =>
      obtain ⟨C,hc',cb,ci,ht⟩ := ih fun t htl => fin t (Or.inr htl)
      have fs := fin s (mem_insert _ _)
      obtain ⟨E,he,ec,ei,eq⟩ := dense s (Two.finite_real h fs) fs C hc' ci
      refine ⟨E,he,ec.trans cb,ei,?_⟩
      rintro t (rfl | htl)
      · exact eq
      have ft := fin t (Or.inr htl)
      exact mono t (Two.finite_real h ft) ft C hc' ci (ht t htl) E he ec ei
  have hp := (reservoirSite h).inside
  obtain ⟨T,hT,he⟩ := relation_set h hp hp
    (R := fun x y => StemStep M Q (asReal x) (asReal y))
    (stem_step_def h Q hd ((first M 1).toReal h) ((first M 0).toReal h).weaken)
  have serial : Serial (reservoirSite h).carrier T := by
    intro x hx
    obtain ⟨D,⟨hd',di⟩,rfl⟩ := mem_family_iff.mp hx
    obtain ⟨n,hn⟩ := Ramp.minimum di
    have u := inter_mem_reals h hd' (tail_mem_reals h (n+1))
    have i : (D ∩ {j | n+1 ≤ j}).Infinite :=
      (di.sdiff (finite_Iic n)).mono (show D \ Iic n ⊆ D ∩ {j | n+1 ≤ j} from
        fun _ hj => ⟨hj.1,Nat.lt_of_not_ge hj.2⟩)
    obtain ⟨B,hb,sub,bi,ho⟩ := many _ u i _ (finite_Iic n).powerset
      (fun _ hs => (finite_Iic n).subset hs)
    have hm : real B ∈ (reservoirSite h).carrier := mem_family.mpr ⟨hb,bi⟩
    refine ⟨_,hm,(he _).mpr ⟨_,hx,_,hm,?_,rfl⟩⟩
    rw [asReal_real,asReal_real]
    exact ⟨n,hn,fun _ hj => (sub hj).1,fun _ hj => (sub hj).2,
      fun s _ hs => ho s (fun _ hj => hs _ hj)⟩
  obtain ⟨Y,hy,ya,yi,hyq⟩ := dense ∅ (empty_real h) finite_empty A ha hi
  obtain ⟨u,hu,h0,hm,hs⟩ := hc _ hp _ hT serial (real Y) (mem_family.mpr ⟨hy,yi⟩)
  choose B hb e using fun i => mem_family_iff.mp (hm i)
  have graph : omegaGraph (fun i => real (B i)) ∈ M := by rwa [funext e]
  have step (i : ℕ) : StemStep M Q (B i) (B (i+1)) := by
    obtain ⟨x,_,y,_,ht,ht'⟩ := (he _).mp (hs i)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ht'
    rwa [← e,← e (i+1),asReal_real,asReal_real] at ht
  unfold StemStep at step
  choose f hmin hsub hlt hq using step
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun i => hlt i _ (hmin (i+1)).1)
  have anti : Antitone B := antitone_nat_of_succ_le hsub
  have sub : range f ⊆ Y := by
    rw [← real_inj ((e 0).trans h0)]
    rintro _ ⟨i,rfl⟩
    exact anti (Nat.zero_le i) (hmin i).1
  refine ⟨_,minima h graph hmin,sub.trans ya,infinite_range_of_injective inc.injective,?_⟩
  intro s fs se
  rcases s.eq_empty_or_nonempty with rfl | ne
  · exact ⟨Y,hy,yi,hyq,fun _ hj _ => sub hj⟩
  have hmax := Nat.sSup_mem ne fs.bddAbove
  obtain ⟨n,en⟩ := se hmax
  refine ⟨B (n+1),(hb _).1,(hb _).2,hq n s (Two.finite_real h fs)
    (fun _ hj => (le_csSup fs.bddAbove hj).trans en.ge),?_⟩
  rintro _ ⟨i,rfl⟩ hi'
  exact anti (Nat.succ_le_of_lt (inc.lt_iff_lt.mp (hi' _ (en.symm ▸ hmax)))) (hmin i).1

end Idempotent_Ultrafilters.Universe
