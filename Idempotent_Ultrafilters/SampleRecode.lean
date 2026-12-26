module

public import Idempotent_Ultrafilters.RawIsomorphism
public import Idempotent_Ultrafilters.SampleGenericAntichain
public import Idempotent_Ultrafilters.CutSmall

/-! # Transporting countability and event tables between label systems -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {N : Set V} {I : Type} [Preorder I] (S T : Site N I)

/-- The recoding correspondence is a partial function on the ambient
universe, defined at every old code. -/
theorem recode_graph (hn : TransitiveZF N) (iso : S.GroundIso T (OrderIso.refl I)) :
    ∃ f ∈ N, Functional f ∧ ∀ p, ZFSet.pair (S.code p) (T.code p) ∈ f := by
  obtain ⟨f,mf,ef⟩ := S.map_graph T hn _ iso
  refine ⟨f,mf,?_,fun p => (ef _ _).mpr ⟨p,rfl,rfl⟩⟩
  intro x y z a b
  obtain ⟨p,px,rfl⟩ := (ef _ _).mp a
  obtain ⟨q,qx,rfl⟩ := (ef _ _).mp b
  rw [S.inj (px.trans qx.symm)]

theorem recode_small (hn : TransitiveZF N) (iso : S.GroundIso T (OrderIso.refl I))
    {A : Set I} (hs : SmallSet N (S.labels A)) : SmallSet N (T.labels A) := by
  obtain ⟨f,mf,hf,ef⟩ := S.recode_graph T hn iso
  apply SmallSet.of_cover hn hs mf hf
  intro x hx
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp hx
  exact ⟨_,ZFSet.mem_range.mpr ⟨p,rfl⟩,ef p.val⟩

theorem recode_ccc (hn : TransitiveZF N) (iso : S.GroundIso T (OrderIso.refl I))
    (ccc : ∀ A, S.MaximalFamily A → SmallSet N (S.labels A)) :
    ∀ A, T.MaximalFamily A → SmallSet N (T.labels A) := by
  intro A ha
  refine S.recode_small T hn iso (ccc A ⟨?_,ha.apart,ha.cover⟩)
  obtain ⟨f,mf,hf,ef⟩ := S.recode_graph T hn iso
  obtain ⟨t,mt,et⟩ := ha.coded
  apply S.coded_of_def hn (R := fun x => applyGraph f x ∈ t)
  · exact ((Term.param mf).app (first N 0) hn (fun _ _ => hf)).mem (Term.param mt)
  · intro p
    rw [hf.apply_eq (ef p)]
    exact et p

/-- Relabel the first argument of a table while leaving the entire
secondary index set unchanged. -/
theorem recode_table (hn : TransitiveZF N) (iso : S.GroundIso T (OrderIso.refl I))
    {H X : V} (mh : H ∈ N) (mx : X ∈ N) :
    ∃ H' ∈ N, ∀ p, ∀ x ∈ X, ZFSet.pair (T.code p) x ∈ H' ↔ ZFSet.pair (S.code p) x ∈ H := by
  obtain ⟨f,mf,hf,ef⟩ := T.recode_graph S hn (S.map_inverse T _ iso)
  have a := (Term.param mf).app (first N 1) hn (fun _ _ => hf)
  obtain ⟨H',mh',eh⟩ := relation_set hn T.inside mx
    (R := fun y x => ZFSet.pair (applyGraph f y) x ∈ H)
    ((Term.param mh).relation a (first N 0).weaken hn)
  refine ⟨H',mh',fun p x hx => ?_⟩
  rw [eh,← hf.apply_eq (ef p)]
  constructor
  · rintro ⟨_,_,_,_,e,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact e
  · exact fun e => ⟨_,T.point p,_,hx,e,rfl⟩

end Idempotent_Ultrafilters.Universe.Site
