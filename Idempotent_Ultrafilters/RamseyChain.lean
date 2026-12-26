module

public import Idempotent_Ultrafilters.RamseyDomain
public import Idempotent_Ultrafilters.RamseyTable

/-! # Fusion by internally coded descending chains -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Ramp
open Set

variable {g : V}

def Refine (M : Set V) (g : V) (A B : Set ℕ) :=
  ∃ n, MinAt A n ∧ B ⊆ A ∧ (∀ j ∈ B, n < j) ∧
    ∀ s ∈ reals M, (∀ j ∈ s, j ≤ n) → Hom M g s B

theorem refine_def (h : TransitiveZF M) (hg : g ∈ M) (hf : Functional g)
    {k : ℕ} {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) :
    Definable M (fun v => Refine M g (a v) (b v)) := by
  unfold Refine
  apply exNat h
  have n := (first M k).num h
  refine (least h ha.weaken n).and ((subsetReal h hb.weaken ha.weaken).and (Definable.and ?_ ?_))
  · apply allNat h
    have j := (first M (k+1)).num h
    exact (FilterTest.digit j hb.weaken.weaken).imp ((n.lift.mem j).congr fun _ _ => nat_mem)
  · apply FilterTest.forallReal h
    have s := (first M (k+1)).toReal h
    refine Definable.imp ?_ (hom_def h hg hf s hb.weaken.weaken)
    apply allNat h
    have j := (first M (k+2)).num h
    exact (FilterTest.digit j s.weaken).imp (Diagonal.le j n.lift.lift)

theorem refine_exists (h : TransitiveZF M) (hr : RamseyDomain M) (hg : g ∈ M)
    (hf : Functional g) {A : Set ℕ} (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B.Infinite ∧ Refine M g A B := by
  obtain ⟨n,hn⟩ := minimum hi
  have e := inter_mem_reals h ha (tail_mem_reals h (n+1))
  have i : (A ∩ {j | n+1 ≤ j}).Infinite :=
    (hi.sdiff (finite_Iic n)).mono (show A \ Iic n ⊆ A ∩ {j | n+1 ≤ j} from
      fun _ hj => ⟨hj.1,Nat.lt_of_not_ge hj.2⟩)
  obtain ⟨B,hb,sub,inf,ho⟩ := thin_many h hr hg hf (finite_Iic n).powerset e i
  exact ⟨B,hb,inf,n,hn,fun _ hj => (sub hj).1,fun _ hj => (sub hj).2,
    fun s hs he => ho s (fun _ hj => he _ hj) hs⟩

theorem chain (h : TransitiveZF M) (hc : DependentChoice M) (hr : RamseyDomain M)
    (hg : g ∈ M) (hf : Functional g) {A : Set ℕ} (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B : ℕ → Set ℕ, omegaGraph (fun i => real (B i)) ∈ M ∧ B 0 = A ∧
      (∀ i, B i ∈ reals M ∧ (B i).Infinite) ∧ ∀ i, Refine M g (B i) (B (i+1)) := by
  have hp := (reservoirSite h).inside
  obtain ⟨T,hT,he⟩ := relation_set h hp hp
    (R := fun x y => Refine M g (asReal x) (asReal y))
    (refine_def h hg hf ((first M 1).toReal h) ((first M 0).toReal h).weaken)
  have hs : Serial (reservoirSite h).carrier T := by
    intro x hx
    obtain ⟨D,⟨hd,di⟩,rfl⟩ := mem_family_iff.mp hx
    obtain ⟨B,hb,bi,hr'⟩ := refine_exists h hr hg hf hd di
    have hm : real B ∈ (reservoirSite h).carrier := mem_family.mpr ⟨hb,bi⟩
    exact ⟨real B,hm,(he _).mpr ⟨_,hx,_,hm,by rwa [asReal_real,asReal_real],rfl⟩⟩
  obtain ⟨u,hu,h0,hm,hs'⟩ := hc _ hp _ hT hs (real A) (mem_family.mpr ⟨ha,hi⟩)
  choose B hb e using fun i => mem_family_iff.mp (hm i)
  refine ⟨B,by rwa [show (fun i => real (B i)) = u from funext e],
    real_inj ((e 0).trans h0),hb,?_⟩
  intro i
  obtain ⟨x,_,y,_,ht,ht'⟩ := (he _).mp (hs' i)
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ht'
  rwa [← e,← e (i+1),asReal_real,asReal_real] at ht

theorem minima (h : TransitiveZF M) {B : ℕ → Set ℕ}
    (hu : omegaGraph (fun i => real (B i)) ∈ M) {f : ℕ → ℕ}
    (he : ∀ i, MinAt (B i) (f i)) : range f ∈ reals M := by
  have hd : Definable M (fun v : Env 1 => num (v 0) ∈ range f) := by
    change Definable M (fun v : Env 1 => ∃ i, f i = num (v 0))
    apply exNat h
    have t := Diagonal.term h hu ((first M 1).num h)
    apply (least h (a := fun v => B (num (v 0))) t ((first M 0).num h).lift).congr
    intro v _
    have e := he (num (v 0))
    exact ⟨fun u => le_antisymm (e.2 _ u.1) (u.2 _ e.1),fun eq => eq ▸ e⟩
  exact (realAbstraction h (fun _ : Env 0 => fun n => n ∈ range f) hd).closed
    Fin.elim0 (fun i => Fin.elim0 i)

end Ramp

end Idempotent_Ultrafilters.Universe
