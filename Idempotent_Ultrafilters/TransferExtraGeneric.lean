module

public import Idempotent_Ultrafilters.TransferExtraAlgebra

/-! # Projection of generic filters to the generated order -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {G : Set P} {W R A B F : V}

theorem project_iff (h : TransitiveZF M) (mw : W ∈ M) (mr : R ∈ M) (A : V) :
    A ∈ (S.subsite h mw mr).labels (S.projection G W R) ↔ S.Built W R A ∧ S.occurs G A := by
  constructor
  · intro e
    obtain ⟨⟨p,hp⟩,rfl⟩ := ZFSet.mem_range.mp e
    exact ⟨(S.view W R p).property.1,hp⟩
  · rintro ⟨b,x,hx,ax⟩
    let p := (S.view W R).symm ⟨A,b,_,ax⟩
    have ep : (S.view W R p).val = A := by simp [p]
    have hp : p ∈ S.projection G W R := by
      show S.occurs G (S.view W R p).val
      rw [ep]
      exact ⟨x,hx,ax⟩
    exact ZFSet.mem_range.mpr ⟨⟨p,hp⟩,ep⟩

theorem occurs_nor (h : TransitiveZF M) (hg : S.GroundGeneric G) (mf : F ∈ M)
    (df : ∀ y ∈ F, S.Built W R y) :
    S.occurs G (S.misses (ZFSet.sUnion F)) ↔ ¬ ∃ a ∈ F, S.occurs G a := by
  rw [S.occurs_misses h hg (h.unions _ mf) (S.build_union_down df),S.occurs_union]

theorem projection_filter (h : TransitiveZF M) (mw : W ∈ M) (mr : R ∈ M)
    (hg : S.GroundGeneric G) : IsFilter (S.projection G W R) := by
  have get {A} (b : S.Built W R A) (e : S.occurs G A) :
      ∃ p ∈ S.projection G W R, (S.view W R p).val = A := by
    obtain ⟨⟨p,hp⟩,ep⟩ := ZFSet.mem_range.mp ((S.project_iff h mw mr A).mpr ⟨b,e⟩)
    exact ⟨p,hp,ep⟩
  constructor
  · have df : ∀ y ∈ (∅ : V), S.Built W R y := fun y hy => (ZFSet.notMem_empty y hy).elim
    obtain ⟨p,hp,_⟩ := get (S.build_nor h h.empty df)
      ((S.occurs_nor h hg h.empty df).mpr fun ⟨_,hy,_⟩ => ZFSet.notMem_empty _ hy)
    exact ⟨p,hp⟩
  · rintro p q ⟨x,hx,ax⟩ pq
    exact ⟨x,hx,show S.code x ∈ (S.view W R q).val from
      (show (S.view W R p).val ⊆ (S.view W R q).val from pq) ax⟩
  · intro p q hp hq
    let x := (S.view W R p).val
    let y := (S.view W R q).val
    have dx : S.Built W R x := (S.view W R p).property.1
    have dy : S.Built W R y := (S.view W R q).property.1
    let f : V := {S.misses x,S.misses y}
    have mf : f ∈ M := h.pairing _ (S.misses_mem h dx.mem) _ (S.misses_mem h dy.mem)
    have df : ∀ a ∈ f, S.Built W R a := by
      intro z hz
      rcases ZFSet.mem_pair.mp hz with rfl | rfl
      · exact S.build_neg h dx
      · exact S.build_neg h dy
    have t : ¬∃ a ∈ f, S.occurs G a := by
      rintro ⟨a,ha,e⟩
      rcases ZFSet.mem_pair.mp ha with rfl | rfl
      · exact (S.occurs_misses h hg dx.mem (S.built_props dx).2.1).mp e hp
      · exact (S.occurs_misses h hg dy.mem (S.built_props dy).2.1).mp e hq
    obtain ⟨r,hr,er⟩ := get (S.build_nor h mf df) ((S.occurs_nor h hg mf df).mpr t)
    have l {a} (da : S.Built W R a) (ea : S.misses a ∈ f) : (S.view W R r).val ⊆ a := by
      have sub : S.misses a ⊆ ZFSet.sUnion f :=
        fun _ h => ZFSet.mem_sUnion.mpr ⟨_,ea,h⟩
      rw [er]
      simpa only [(S.built_props da).2.2] using S.misses_anti sub
    exact ⟨r,hr,l dx (ZFSet.mem_pair.mpr (Or.inl rfl)),l dy (ZFSet.mem_pair.mpr (Or.inr rfl))⟩

theorem projection_generic (h : TransitiveZF M) (mw : W ∈ M) (mr : R ∈ M)
    (hg : S.GroundGeneric G) :
    (S.subsite h mw mr).GroundGeneric (S.projection G W R) := by
  let T := S.subsite h mw mr
  refine ⟨S.projection_filter h mw mr hg,?_⟩
  intro D md den
  let f := T.carrier ∩ D
  have mf : f ∈ M := internal_inter h T.inside md
  have df : ∀ y ∈ f, S.Built W R y := by
    intro y hy
    obtain ⟨p,rfl⟩ := (T.elements y).mp (ZFSet.mem_inter.mp hy).1
    exact (S.view W R p).property.1
  by_cases e : ∃ a ∈ f, S.occurs G a
  · obtain ⟨a,ha,ea⟩ := e
    obtain ⟨⟨p,hp⟩,ep⟩ := ZFSet.mem_range.mp ((S.project_iff h mw mr a).mpr ⟨df a ha,ea⟩)
    exact ⟨p,hp,ep.symm ▸ (ZFSet.mem_inter.mp ha).2⟩
  obtain ⟨⟨p,_⟩,ep⟩ := ZFSet.mem_range.mp ((S.project_iff h mw mr _).mpr
    ⟨S.build_nor h mf df,(S.occurs_nor h hg mf df).mpr e⟩)
  obtain ⟨q,hq,qp⟩ := den p
  have tq : T.code q ∈ f := ZFSet.mem_inter.mpr ⟨T.point q,hq⟩
  have l : T.code q ⊆ T.code p := qp
  obtain ⟨x,hx⟩ := (S.view W R q).property.2
  obtain ⟨v,ev⟩ := (S.elements _).mp ((S.built_props (df _ tq)).1 hx)
  have n : S.code v ∈ S.misses (ZFSet.sUnion f) := by
    rw [ev,← ep]
    exact l hx
  exact ((S.code_misses _ v).mp n v le_rfl
    (ZFSet.mem_sUnion.mpr ⟨_,tq,ev.symm ▸ hx⟩)).elim

end Idempotent_Ultrafilters.Universe.Site
