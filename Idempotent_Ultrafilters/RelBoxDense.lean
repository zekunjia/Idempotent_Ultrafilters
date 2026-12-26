module

public import Idempotent_Ultrafilters.RelBoxCode

/-! # Internal fusion of a countable family of open dense rectangles -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set
open Selective (Near)

variable {M : Set V} {r : Mixed.Family}

theorem Box.fusion (h : TransitiveZF M) (hr : IsUF M r) {F : ℕ → Box M r}
    (hf : omegaGraph (fun i => (F i).code) ∈ M)
    (hs : ∀ i, (F (i+1)).Inside (F i)) :
    ∃ x ∈ reals M, ∃ y ∈ reals M, ∀ n, (F n).Has x y := by
  have ht (i j : ℕ) (e : i ≤ j) : (F j).Inside (F i) := by
    induction j, e using Nat.le_induction with
    | base => exact Inside.refl _
    | succ j _ ih => exact (hs j).trans ih
  let c (a : Field) (i) := part a (F i).D (F i).x (F i).y
  have t (a : Field) : RealTerm M (fun v : Env 2 => c a (num (v 0))) := by
    simpa only [read_code hr] using read_term h a (Diagonal.term h hf ((first M 1).num h))
  have aux (a : Field) (ha : ∀ i j, i ≤ j → Near (F i).D (c a i) (c a j)) :
      ∃ z ∈ reals M, ∀ i, Near (F i).D (c a i) z := by
    let Z := {k | ∃ i, k ∉ (F i).D ∧ k ∈ c a i}
    have test : Definable M fun v : Env 1 => num (v 0) ∈ Z := by
      apply exNat h
      have k := ((first M 0).num h).lift
      exact (FilterTest.digit k (t .mask)).neg.and (FilterTest.digit k (t a))
    have hz := realAbstraction h (fun _ : Env 0 => fun i => i ∈ Z) test
    refine ⟨Z,hz.closed Fin.elim0 (fun i => Fin.elim0 i),?_⟩
    intro i k hk
    refine ⟨fun hm => ⟨i,hk,hm⟩,?_⟩
    rintro ⟨j,hj,hm⟩
    rcases le_total i j with e|e
    · exact (ha i j e k hk).mpr hm
    · exact (ha j i e k hj).mp hm
  obtain ⟨x,mx,hx⟩ := aux .left (fun i j e => (ht i j e).2.1)
  obtain ⟨y,my,hy⟩ := aux .right (fun i j e => (ht i j e).2.2)
  exact ⟨x,mx,y,my,fun i => ⟨hx i,hy i⟩⟩

theorem dense_box (h : TransitiveZF M) (hc : InternalChoice M) (hr : IsUF M r)
    {P : ℕ → Set ℕ → Prop}
    (ht : Definable M fun v : Env 2 => P (num (v 0)) (asReal (v 1)))
    (hd : ∀ i (Q : Box M r), ∃ R : Box M r, R.Inside Q ∧
      ∀ z ∈ reals M, Near R.D R.x z → P i z) : ∃ z ∈ reals M, ∀ i, P i z := by
  obtain ⟨A,ha,ea⟩ := Box.carrier h hr
  let T (i : ℕ) (x y : V) := Box.Shrinks M y x ∧ ∀ z ∈ reals M,
    Near (Box.read M .mask y) (Box.read M .left y) z → P i z
  have total (i : ℕ) : ∀ x ∈ A, ∃ y ∈ A, T i x y := by
    intro x hx
    obtain ⟨Q,rfl⟩ := (ea _).mp hx
    obtain ⟨R,sub,d⟩ := hd i Q
    refine ⟨_,(ea _).mpr ⟨R,rfl⟩,(Box.shrinks_code hr R Q).mpr sub,?_⟩
    simpa only [Box.read_code hr,Box.part] using d
  have rt : Play.Rule M T := by
    intro k i x y hi hx hy
    apply (Box.shrinks_def h hy hx).and
    apply FilterTest.forallReal h
    have z := (first M k).toReal h
    apply (near_def h (Box.read_term h .mask hy.weaken)
      (Box.read_term h .left hy.weaken) z).imp
    have test := ht.reindex (Fin.cons (0 : Fin (k+2)) (fun _ : Fin 1 => 1))
    apply (((first M (k+1)).eq hi.lift.lift).and test).ex.congr
    intro v hv
    change (∃ w ∈ M, w = nat (i (drop v)) ∧ P (num w) (asReal (v 0))) ↔ _
    constructor
    · rintro ⟨_,_,rfl,hp⟩
      rwa [num_nat] at hp
    · exact fun e => ⟨_,nat_mem_model h _,rfl,by rwa [num_nat]⟩
  have start := (ea _).mpr ⟨Box.start h hr,rfl⟩
  obtain ⟨f,hf,_,hm,step⟩ := Play.chain h (hc.dependentChoice h) ha start rt total
  choose F ef using fun i => (ea _).mp (hm i)
  have seq : omegaGraph (fun i => (F i).code) ∈ M := by
    rwa [show (fun i => (F i).code) = f from funext ef]
  have sub (i : ℕ) : (F (i+1)).Inside (F i) := by
    rw [← Box.shrinks_code hr,ef,ef]
    exact (step i).1
  obtain ⟨z,hz,_,_,he⟩ := Box.fusion h hr seq sub
  refine ⟨z,hz,fun i => (step i).2 z hz ?_⟩
  rw [← ef,Box.read_code hr,Box.read_code hr]
  exact (he (i+1)).1

end Idempotent_Ultrafilters.Universe.Rel
