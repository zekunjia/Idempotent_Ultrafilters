module

public import Idempotent_Ultrafilters.MassFine

/-! # Compactness for families of ground tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter

variable {A X : V} {P : V → V → Prop}

/-- An external ultrafilter realizing all the finite requirements while
retaining an internal trace. No choice of individual witnesses has to be
part of the data. -/
theorem consistent (h : TransitiveZF M) (hc : InternalChoice M) (ha : A ∈ M) (hx : X ∈ M)
    (d : ∀ {k} {a x : Env k → V}, Term M a → Term M x →
      Definable M fun v => P (a v) (x v))
    (sat : ∀ F, F ⊆ A → FiniteV F → ∃ x ∈ X, ∀ a ∈ F, P a x) :
    ∃ u : Ultrafilter V, Trace M u.toFilter ∧ (∀ᶠ x in u, x ∈ X) ∧
      ∀ a ∈ A, ∀ᶠ x in u, P a x := by
  let T (F : V) := ZFSet.sep (fun x => ∀ a ∈ F, P a x) X
  have term : Term M fun v : Env 1 => T (v 0) := by
    apply (Term.param hx).comprehend h (fun v x => ∀ a ∈ v 0, P a x)
    apply Tower.ball h (first M 0).weaken
    exact d (first M 2) (first M 1).weaken
  obtain ⟨F,mf,ef⟩ := Fine.finite_subsets h ha
  obtain ⟨D,md,ed⟩ := term.image h mf
  have mem (s : V) (sa : s ⊆ A) (fs : FiniteV s) : T s ∈ D :=
    (ed _).mpr ⟨s,(ef s).mpr ⟨sa,fs⟩,rfl⟩
  have empty : (∅ : V) ⊆ A := fun _ e => (ZFSet.notMem_empty _ e).elim
  have sub (x : V) (mx : x ∈ D) : x ⊆ X := by
    obtain ⟨s,_,rfl⟩ := (ed x).mp mx
    exact fun _ e => (ZFSet.mem_sep.mp e).1
  have down {s t : V} (st : s ⊆ t) : T t ⊆ T s := by
    intro x e
    obtain ⟨a,b⟩ := ZFSet.mem_sep.mp e
    exact ZFSet.mem_sep.mpr ⟨a,fun i hi => b i (st hi)⟩
  have bs : Fine.Basis D := by
    refine ⟨⟨_,mem ∅ empty FiniteV.empty⟩,?_,?_⟩
    · intro x ex
      obtain ⟨s,ms,rfl⟩ := (ed x).mp ex
      obtain ⟨a,b⟩ := (ef _).mp ms
      obtain ⟨y,my,e⟩ := sat s a b
      exact ⟨y,ZFSet.mem_sep.mpr ⟨my,e⟩⟩
    · intro x ex y ey
      obtain ⟨s,ms,rfl⟩ := (ed x).mp ex
      obtain ⟨t,mt,rfl⟩ := (ed y).mp ey
      obtain ⟨a,b⟩ := (ef _).mp ms
      obtain ⟨c,d'⟩ := (ef _).mp mt
      have su : s ∪ t ⊆ A := fun _ e => (ZFSet.mem_union.mp e).elim (fun e => a e) (fun e => c e)
      exact ⟨_,mem _ su (b.union d'),down (fun _ e => ZFSet.mem_union.mpr (.inl e)),
        down (fun _ e => ZFSet.mem_union.mpr (.inr e))⟩
  obtain ⟨u,tr,inside,hit⟩ := extend h hc hx md sub bs
  refine ⟨u,tr,inside,?_⟩
  intro a ma
  have one : insert a (∅ : V) ⊆ A := fun _ e =>
    (ZFSet.mem_insert_iff.mp e).elim (fun x => x.symm ▸ ma) (fun e => empty e)
  filter_upwards [hit _ (mem _ one (FiniteV.empty.insert a))] with x ex
  exact (ZFSet.mem_sep.mp ex).2 a (ZFSet.mem_insert_iff.mpr (.inl rfl))

end Idempotent_Ultrafilters.Universe.Mass
