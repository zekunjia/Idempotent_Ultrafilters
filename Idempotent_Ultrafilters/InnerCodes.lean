module

public import Idempotent_Ultrafilters.RealOrdinalHull
public import Idempotent_Ultrafilters.SeedCover

/-! # Sets of definition codes and their decoding maps -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace realInner
open Hierarchy

theorem param_inside (h : TransitiveZF M) {x : V} (hx : x ∈ M ∩ seedParams M) :
    x ∈ seedParams (realInner M) := by
  refine seedParams.least (T := seedParams (realInner M)) h (fun _ _ => seedParams.ordinal)
    (fun A ha => seedParams.real (A := A) ?_) (fun _ ha _ hb => Seed.ordered ha hb) hx
  rwa [same_reals h]

theorem bound_codes (h : TransitiveZF M) {A : V} (ha : A ∈ realInner M) :
    ∃ B ∈ realInner M, (∀ p ∈ B, p ∈ seedParams (realInner M)) ∧
      ∀ y ∈ A, ∃ p ∈ B, Presents M p y := by
  let R (y p : V) := p ∈ seedParams M ∧ Presents M p y
  have hd := (seedParams.test h (top M (seedParams M) 1)).and
    (presents_named h (top M (seedParams M) 1) (top M (seedParams M) 0).weaken)
  obtain ⟨C,hc,he⟩ := collect h (R := R) hd.forget (subset M ha) (fun _ hy =>
    (presented h).mp (inner_hull (inner_down ha hy)))
  obtain ⟨L,hl,cl⟩ := bounded h hc
  have ht := seedParams.test h (top M (seedParams M) 0)
  obtain ⟨B,hb,eb⟩ := ht.forget.separate h (hl.mem h)
  have code (p) (hp : p ∈ B) : p ∈ M ∩ seedParams M :=
    ⟨h.transitive hb hp,((eb _).mp hp).2⟩
  have hn := layer_named (S := seedParams M) h (fun _ _ => seedParams.ordinal) hl
  refine ⟨B,(seed_visible h).by_mem h hb ?_ (fun _ hp => seedParams.mem_inner h (code _ hp)),
    fun _ hp => param_inside h (code _ hp),?_⟩
  · exact (((top M (seedParams M) 0).mem (hull_expr hn)).and ht).congr
      (fun _ _ => (eb _).symm)
  · intro y hy
    obtain ⟨p,hp,e⟩ := he y hy
    exact ⟨p,(eb _).mpr ⟨hl.transitive h cl hp,e.1⟩,e.2⟩

theorem seed_cover (h : TransitiveZF M) : SeedCover (realInner M) := by
  intro A ha
  obtain ⟨B,hb,hp,he⟩ := bound_codes h ha
  let T := top M (seedParams M)
  obtain ⟨F,hf,ef⟩ := relation_set h (subset M hb) (subset M ha) (R := Presents M)
    (presents_named h (T 1) (T 0).weaken).forget
  refine ⟨B,hb,hp,F,(seed_visible h).by_mem h hf ?_ ?_,?_,?_⟩
  · have hb' := hull_expr (n := 1) (inner_hull hb)
    have ha' := hull_expr (n := 2) (inner_hull ha)
    have ht : Named M (seedParams M) (fun v : Env 1 =>
        ∃ p ∈ B, ∃ y ∈ A, Presents M p y ∧ ZFSet.pair p y = v 0) := by
      apply hb'.someIn h
      apply ha'.someIn h
      exact (presents_named h (T 1).weaken (T 2)).and
        (((T 1).weaken.pair (T 2) h).eq (T 0).weaken.weaken)
    exact ht.congr fun _ _ => (ef _).symm
  · intro z hz
    obtain ⟨p,hp',y,hy,_,rfl⟩ := (ef _).mp hz
    exact ordered_mem (zf h) (inner_down hb hp') (inner_down ha hy)
  · intro p y z hy hz
    obtain ⟨a,_,b,_,e,eq⟩ := (ef _).mp hy
    obtain ⟨c,_,d,_,f,eq'⟩ := (ef _).mp hz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq'
    exact Presents.unique h e f
  · intro y hy
    obtain ⟨p,hp',e⟩ := he _ hy
    exact ⟨p,hp',(ef _).mpr ⟨p,hp',y,hy,e,rfl⟩⟩

end realInner

end Idempotent_Ultrafilters.Universe
