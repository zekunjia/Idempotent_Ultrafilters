module

public import Idempotent_Ultrafilters.StrongRegular
public import Idempotent_Ultrafilters.UniverseChoicePicks

/-!
# Uniform ordinal bounds on an internal family of covers

Choice and collection supply internal selectors for a family of
definable requests. Regularity then bounds the domains of the individual
covering maps by one ordinal, regardless of repetitions in the cover
of the family.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {K F a : V}

theorem InternalChoice.select_definable (hc : InternalChoice M) (h : TransitiveZF M)
    (hf : F ∈ M) {P : V → V → Prop}
    (hp : Definable M (fun v : Env 2 => P (v 1) (v 0)))
    (ht : ∀ X ∈ F, ∃ Y ∈ M, P X Y) :
    ∃ f : V → V, Endomap M f ∧ ∀ X ∈ F, P X (f X) := by
  obtain ⟨B,hb,he⟩ := collect h hp hf ht
  obtain ⟨R,hr,er⟩ := relation_set h hf hb (R := P)
    (hp.reindex (Fin.cons (1 : Fin 2) (fun _ : Fin 1 => 0)))
  obtain ⟨g,hg,hu,hg'⟩ := hc.picks h _ hb
  let f (X : V) := applyGraph g (successors B R X)
  refine ⟨f,fun t => (Term.param hg).app (successors_definable h hb hr t) h (fun _ _ => hu),?_⟩
  intro X hx
  obtain ⟨Y,hy,hy'⟩ := he X hx
  have hn : Y ∈ successors B R X :=
    mem_successors.mpr ⟨hy,(er _).mpr ⟨X,hx,Y,hy,hy',rfl⟩⟩
  have hm : f X ∈ successors B R X := hg' _ (successors_mem h hb hr (h.transitive hf hx))
    (fun _ he' => (mem_successors.mp he').1) ⟨Y,hn⟩
  obtain ⟨x,_,y,_,p,e⟩ := (er _).mp (mem_successors.mp hm).2
  obtain ⟨rfl,eq⟩ := ZFSet.pair_inj.mp e
  exact eq ▸ p

namespace StrongLimit

def Enumerates (a X f : V) : Prop :=
  Functional f ∧ ∀ x ∈ X, ∃ i ∈ a, ZFSet.pair i x ∈ f

theorem enumerates_def (h : TransitiveZF M) {k : ℕ} {b X f : Env k → V}
    (hb : Term M b) (hx : Term M X) (hf : Term M f) :
    Definable M (fun v => Enumerates (b v) (X v) (f v)) := by
  unfold Enumerates
  apply (functional_def h hf).and
  apply Tower.ball h hx
  apply Tower.bex h hb.weaken
  exact hf.weaken.weaken.relation (first M (k+1)) (first M k).weaken h

theorem bound_family (e : StrongLimit M K) (h : TransitiveZF M) (hc : InternalChoice M)
    (hf : F ∈ M) (hs : BelowSize M K F) (he : ∀ X ∈ F, BelowSize M K X) :
    ∃ b ∈ K, ∃ u : V → V, Endomap M u ∧ ∀ X ∈ F, Enumerates b X (u X) := by
  let P (X y : V) := y ∈ K ∧ ∃ g ∈ M, Enumerates y X g
  have hp : Definable M (fun v : Env 2 => P (v 1) (v 0)) := by
    apply ((first M 1).mem (Term.param e.mem)).and
    apply Hierarchy.exValue
    exact enumerates_def h (first M 1).weaken (first M 0).weaken.weaken (first M 2)
  have ht (X) (hx : X ∈ F) : ∃ y ∈ M, P X y := by
    obtain ⟨y,hy,g,hg,he'⟩ := he X hx
    exact ⟨y,h.transitive e.mem hy,hy,g,hg,he'⟩
  obtain ⟨f,hf',hsel⟩ := hc.select_definable h hf hp ht
  obtain ⟨r,hr,hv,hr'⟩ := hf'.graph h hf
  obtain ⟨b,hb,hbound⟩ := e.bound h hf hs hr hv
  refine ⟨b,hb,hc.select_definable h hf (P := Enumerates b)
    (enumerates_def h (Term.param (h.transitive e.mem hb)) (first M 0).weaken (first M 1)) ?_⟩
  intro X hx
  obtain ⟨hy,t,ht',hv',ht''⟩ := hsel X hx
  have sub := (e.ordinal.mem hb).subset_of_mem (hbound X hx _ hy (hr' X hx))
  refine ⟨t,ht',hv',fun x hx' => ?_⟩
  obtain ⟨j,hj,hjx⟩ := ht'' x hx'
  exact ⟨j,sub hj,hjx⟩

/-- Combine the outer and inner covers without requiring either of
them to be total or injective. -/
theorem pair_cover (h : TransitiveZF M) {b g Y : V} (hf : F ∈ M)
    (ha : a ∈ M) (hb : b ∈ M) (hg : g ∈ M) (hu : Functional g)
    (hc : ∀ X ∈ F, ∃ i ∈ a, ZFSet.pair i X ∈ g)
    {u : V → V} (ht : Endomap M u) (he : ∀ X ∈ F, Enumerates b X (u X))
    (hy : Y ∈ M) (hp : ∀ i ∈ a, ∀ j ∈ b, ZFSet.pair i j ∈ Y) :
    ∃ f ∈ M, Functional f ∧ ∀ x ∈ ZFSet.sUnion F, ∃ k ∈ Y, ZFSet.pair k x ∈ f := by
  let R (k x : V) := ∃ i ∈ a, ∃ j ∈ b, ∃ X ∈ F,
    ZFSet.pair i j = k ∧ ZFSet.pair i X ∈ g ∧ ZFSet.pair j x ∈ u X
  have d : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param hb)
    apply Tower.bex h (Term.param hf)
    have i := (first M 2).weaken.weaken
    have j := (first M 3).weaken
    have X := first M 4
    have k := (first M 1).weaken.weaken.weaken
    have x := (first M 0).weaken.weaken.weaken.weaken
    exact ((i.pair j h).eq k).and (((Term.param hg).relation i X h).and ((ht X).relation j x h))
  obtain ⟨f,hf',ef⟩ := relation_set h hy (h.unions F hf) d
  have good {k x : V} (hx : ZFSet.pair k x ∈ f) : R k x := by
    obtain ⟨m,_,y,_,hr,e⟩ := (ef _).mp hx
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact hr
  refine ⟨f,hf',?_,?_⟩
  · intro k x y e d'
    obtain ⟨i,_,j,_,X,hX,rfl,hix,hjx⟩ := good e
    obtain ⟨m,_,n,_,Z,_,eq,hmz,hny⟩ := good d'
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain rfl := hu hix hmz
    exact (he _ hX).1 hjx hny
  · intro x hx
    obtain ⟨X,hX,hx'⟩ := ZFSet.mem_sUnion.mp hx
    obtain ⟨i,hi,hix⟩ := hc X hX
    obtain ⟨j,hj,hjx⟩ := (he X hX).2 x hx'
    exact ⟨_,hp i hi j hj,(ef _).mpr ⟨_,hp i hi j hj,x,hx,
      ⟨i,hi,j,hj,X,hX,rfl,hix,hjx⟩,rfl⟩⟩

end StrongLimit

end Idempotent_Ultrafilters.Universe
