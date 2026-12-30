module

public import Idempotent_Ultrafilters.WeakTrackLambda

/-! # Derivation of the single-selector sentence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.BaireScheme

open Chain

theorem holds_selection (C : Chain .recursion) (v : C.Framed false)
    [v.model.SyntaxLaws] [v.model.DomainLaws] (d : Frame.Weak v.model) (t : v.model.SatAll) :
    C.Holds C.emptyAssignment selection := by
  obtain ⟨p,h⟩ := d.baire_from_one t
  obtain ⟨f,hf⟩ := d.captured (PRCode.Model.Computed.id.unary p)
  obtain ⟨g,rfl⟩ := embed_surjective C R f
  change ∀ i, v.model.read (embed C g) i = d.M.unary p i at hf
  rw [selection,holds_ex]
  refine ⟨g,holds_all.mpr fun B => holds_all.mpr fun T => holds_imp.mpr fun s => ?_⟩
  have cl := (v.holds_satisfies _ _).mp s
  obtain ⟨u,w,r,j,k,l,m⟩ := h (embed C B) (embed C T) cl.2
  obtain ⟨x,hx,ax⟩ := columns v (d.channel_numeric p (embed C T) 0)
  obtain ⟨y,hy,ay⟩ := columns v (d.channel_numeric p (embed C T) 1)
  obtain ⟨z,hz,az⟩ := columns v (d.channel_numeric p (embed C T) 2)
  refine holds_ex.mpr ⟨x,holds_ex.mpr ⟨y,holds_ex.mpr ⟨z,?_⟩⟩⟩
  simp only [tracks,holds_and,holds_track v,v.holds_isSet,holds_upwards v,holds_dense v,holds_separate v]
  refine ⟨?_,?_,?_,hx,hy,hz,ax.symm ▸ u,ay.symm ▸ w,az.symm ▸ r,?_,?_,?_,?_⟩
  · intro i a
    exact (congrFun (congrFun ax i) a).to_iff.trans (by unfold Frame.Weak.channel; rw [← hf]; rfl)
  · intro i a
    exact (congrFun (congrFun ay i) a).to_iff.trans (by unfold Frame.Weak.channel; rw [← hf]; rfl)
  · intro i a
    exact (congrFun (congrFun az i) a).to_iff.trans (by unfold Frame.Weak.channel; rw [← hf]; rfl)
  · exact ax.symm ▸ ay.symm ▸ j
  · exact ax.symm ▸ ay.symm ▸ k
  · intro i a
    obtain ⟨q,hq,b⟩ := l i a
    exact ⟨q,hq,.inl ((congrFun (congrFun az i) q).to_iff.mpr b)⟩
  · rw [holds_sound v]
    intro X _ hit i
    have q := m X (az ▸ hit) i
    rw [request,holds_restricted v]
    simp only [input,val_var,Assignment.cons,embed_repr]
    rw [← ax,← ay] at q
    exact ⟨q.1.mp,q.2⟩

open Low in
theorem selection_local : LocalForm selection := by
  have sn : Small N := Or.inl rfl
  have sr : Small R := Or.inr (Or.inl rfl)
  have a : LocalForm request := satisfied_local _ _ _
  have d : LocalForm (request.subst insert) := a.subst _
  refine ⟨sr,sr,sr,satisfies_local _ _,sr,sr,sr,?_⟩
  simp only [tracks,track,isSet,upwards,dense,separate,initial,sound,hits,FixedTree.wordAt,
    greater,Form.neg,Form.or,Form.iff,lookup,LocalForm,sn,sr,d,true_and]

theorem selection_derived : Derived truthSets selection :=
  derived_weak selection_local fun C v _ _ _ => holds_selection C v

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.BaireScheme
