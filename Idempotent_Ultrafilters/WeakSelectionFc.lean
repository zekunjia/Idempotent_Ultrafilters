module

public import Idempotent_Ultrafilters.WeakTrackFc
public import Idempotent_Ultrafilters.FcCalibration

/-! # Derivation of the single-selector sentence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme

open Chain
open Lambda.Henkin (Frame)

theorem holds_selection (C : Chain .elementary) (v : C.Framed false)
    [v.model.SyntaxLaws] [v.model.DomainLaws] (d : Frame.Weak v.model) (t : v.model.SatAll) :
    C.Holds C.emptyAssignment selection := by
  obtain ⟨p,h⟩ := d.baire_from_one t
  obtain ⟨f,hf⟩ := d.captured (PRCode.Model.Computed.id.unary p)
  obtain ⟨g,rfl⟩ := v.reals f
  change ∀ i, v.model.read (embed C g) i = d.M.unary p i at hf
  rw [selection,holds_ex]
  refine ⟨g,holds_all.mpr fun B => holds_all.mpr fun T => holds_imp.mpr fun s => ?_⟩
  have cl := (v.holds_satisfies _ _).mp s
  obtain ⟨u,w,r,j,k,l,m⟩ := h (embed C B) (embed C T) cl.2
  obtain ⟨x,hx,ax⟩ := columns v (d.channel_numeric p (embed C T) 0)
  obtain ⟨y,hy,ay⟩ := columns v (d.channel_numeric p (embed C T) 1)
  obtain ⟨z,hz,az⟩ := columns v (d.channel_numeric p (embed C T) 2)
  refine holds_ex.mpr ⟨x,holds_ex.mpr ⟨y,holds_ex.mpr ⟨z,?_⟩⟩⟩
  simp only [tracks,holds_and,holds_track v,v.holds_bit,holds_upwards v,holds_dense v,holds_separate v]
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
  · rw [sound,holds_all]
    intro X
    rw [holds_imp,holds_imp,v.holds_bit,holds_all,holds_all]
    intro _ hit i
    have q := m (embed C X) (by
      rw [← az]
      erw [v.numbers.forall]
      intro n
      have a := hit n
      erw [holds_hits v,val_wk,val_wk] at a
      exact a) (embed C i)
    simp only [holds_imp,holds_and,holds_neg,holds_hits v,val_wk,holds_insert,request,holds_restricted v]
    rw [← ax,← ay] at q
    exact ⟨q.1.mp,q.2⟩

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Henkin PRCode.Vocabulary in
theorem selection_finite :
    ∃ heads extra, BasicProof (truthSets :: presentation joint heads extra) BaireScheme.selection := by
  have d : Proves joint (.imp truthSets BaireScheme.selection) :=
    prove_weak joint_tree joint_query.toDomainOps fun C v _ _ _ => BaireScheme.holds_selection C v
  obtain ⟨heads,extra,a⟩ := common_presentation (V := joint) [.imp truthSets BaireScheme.selection]
    (List.forall_mem_singleton.mpr d)
  exact ⟨heads,extra,.mp (a _ (List.mem_singleton_self _)).add first⟩

end Idempotent_Ultrafilters.Higher.Fc.Programs
