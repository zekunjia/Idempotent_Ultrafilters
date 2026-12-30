module

public import Idempotent_Ultrafilters.PureBarrier
public import Idempotent_Ultrafilters.UniverseEnlarge
public import Idempotent_Ultrafilters.RamseyDomain

/-! # Genericity detected by homogeneous sets in a prescribed ultrafilter -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {p : Mixed.Family}

/-- The homogeneous set must be large for the prescribed filter.
Only the colours on infinite reals in the model are relevant. -/
def RamseyAt (M : Set V) (p : Mixed.Family) : Prop :=
  ∀ X : Mixed.Family, family X ∈ M → ∃ B ∈ p,
    ∀ E ∈ reals M, E ⊆ B → E.Infinite → (E ∈ X ↔ B ∈ X)

theorem RamseyAt.generic (r : RamseyAt M p) (h : TransitiveZF M)
    (hp : Mixed.FreeOn (reals M) p) :
    ∃ G : Set (Reservoir M), Generic G ∧ genericFamily G = p := by
  let G := {q : Reservoir M | q.val ∈ p}
  have up {A B : Set ℕ} (a : A ∈ p) (b : B ∈ reals M) (le : (A \ B).Finite) : B ∈ p := by
    rcases hp.either B b with t | t
    · exact t
    exact (Pure.large_infinite h hp (hp.inter a t) le).elim
  refine ⟨G,⟨⟨⟨⟨_,hp.subset hp.univ,Pure.large_infinite h hp hp.univ⟩,hp.univ⟩,
    fun {_ q} a le => up a q.mem le,?_⟩,?_⟩,?_⟩
  · intro a b ha hb
    have both := hp.inter ha hb
    exact ⟨⟨_,hp.subset both,Pure.large_infinite h hp both⟩,both,
      Reservoir.of_subset inter_subset_left,Reservoir.of_subset inter_subset_right⟩
  · rintro D ⟨dense,t,mt,rfl⟩
    let X := {A | A ∈ reals M ∧ ∃ B ∈ reals M, B.Infinite ∧ real B ∈ t ∧ (A \ B).Finite}
    have mx : family X ∈ M := by
      apply byRule h (fun A => ∃ B ∈ reals M, B.Infinite ∧ real B ∈ t ∧ (A \ B).Finite)
      apply exReal h
      have a := ((first M 0).toReal h).weaken
      have b := (first M 1).toReal h
      exact (infinite_def h b).and ((b.mem (Term.param mt)).and (almost_def h a b))
    obtain ⟨A,ha,hom⟩ := r X mx
    obtain ⟨q,hq,le⟩ := dense ⟨A,hp.subset ha,Pure.large_infinite h hp ha⟩
    have sub : q.val ∩ A ⊆ q.val := inter_subset_left
    have fin : (q.val \ A).Finite := le
    have inf : (q.val ∩ A).Infinite := by
      have m : q.val \ (q.val \ A) ⊆ q.val ∩ A :=
        fun i e => ⟨e.1,by_contra fun z => e.2 ⟨e.1,z⟩⟩
      exact (q.inf.sdiff fin).mono m
    have w : q.val ∩ A ∈ X := ⟨inter_mem_reals h q.mem (hp.subset ha),_,q.mem,q.inf,hq,
      by rw [sdiff_eq_empty.mpr sub]; exact finite_empty⟩
    obtain ⟨_,B,mb,ib,tb,e⟩ := (hom _ (inter_mem_reals h q.mem (hp.subset ha))
      inter_subset_right inf).mp w
    exact ⟨⟨B,mb,ib⟩,up ha mb e,tb⟩
  · ext A
    exact ⟨fun ⟨_,hx,e⟩ => e ▸ (show _ ∈ p from hx),
      fun a => ⟨⟨_,hp.subset a,Pure.large_infinite h hp a⟩,a,rfl⟩⟩

theorem Generic.ramseyAt {G : Set (Reservoir M)} (hg : Generic G)
    (h : TransitiveZF M) (hr : RamseyDomain M) : RamseyAt M (genericFamily G) := by
  intro X mx
  let P := fun B => ∀ E ∈ reals M, E ⊆ B → E.Infinite → (E ∈ X ↔ B ∈ X)
  have d : Definable M (fun v : Env 1 => P (asReal (v 0))) := by
    apply FilterTest.forallReal h
    have a := ((first M 0).toReal h).weaken
    have b := (first M 1).toReal h
    apply (subsetReal h b a).imp
    apply (infinite_def h b).imp
    exact ((b.mem (Term.param mx)).iff (a.mem (Term.param mx))).congr
      fun _ _ => by simp only [mem_family]
  have dense : ∀ a : Reservoir M, ∃ b ≤ a, P b.val := by
    intro a
    obtain ⟨B,r,s,i,m⟩ := hr X mx a.val a.mem a.inf
    exact ⟨⟨_,r,i⟩,Reservoir.of_subset s,m⟩
  obtain ⟨a,ha,e⟩ := hg.hit h P d dense
  exact ⟨_,⟨_,ha,rfl⟩,e⟩

theorem ramseyAt_iff_generic (h : TransitiveZF M) (hr : RamseyDomain M)
    (hp : Mixed.FreeOn (reals M) p) :
    RamseyAt M p ↔ ∃ G : Set (Reservoir M), Generic G ∧ genericFamily G = p :=
  ⟨fun r => r.generic h hp,fun ⟨_,hg,e⟩ => e ▸ hg.ramseyAt h hr⟩

end Idempotent_Ultrafilters.Universe
