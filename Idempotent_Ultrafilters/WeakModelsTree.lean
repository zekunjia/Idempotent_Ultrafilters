module

public import Idempotent_Ultrafilters.WeakTree
public import Idempotent_Ultrafilters.WeakModelsLambda
public import Idempotent_Ultrafilters.WeakModelsFc

/-! # Variable-height trees as valid satisfaction queries

The real parameter is chosen once for the entire labelled tree.
Only the numerical code is chosen after the height, and the input
is quantified after both witnesses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

namespace Lambda.Henkin.Frame

def TreeQueries (C : Frame false) :=
  ∀ c : C.Real, ∃ B : C.Real, ∀ h : C.Num, ∃ e : C.Num, C.Valid e ∧
    ∀ X : C.Real, C.Bits X →
      ((∃ V, VarTree.AtHeight h c X V ∧ C.read V C.zero = C.zero) ↔ asserts B e X)

theorem Weak.tree_queries {C : Frame false} (d : Weak C)
    [C.SyntaxLaws] [C.DomainLaws] [VarTree.Laws C] (v : d.V.QueryOps) (h : C.SatAll) :
    C.TreeQueries := by
  obtain ⟨p,valid,realize⟩ := d.tree_compiles v h
  intro c
  obtain ⟨B,_,_,ok⟩ := realize c
  exact ⟨B,fun i => ⟨d.M.unary p i,valid i,ok i⟩⟩

end Lambda.Henkin.Frame

namespace Lambda.Henkin.VarTree

open Chain

def queries : Form [] :=
  let tree : Form [R,N,N,R,R] :=
    bounded (.var (.succ (.succ .zero))) (.succ (.succ (.succ (.succ .zero)))) .zero
  let query : Form [R,N,N,R,R] :=
    satisfied (.var (.succ (.succ (.succ .zero)))) (.var .zero) (.var (.succ .zero))
  .all R (.ex R (.all N (.ex N (.and (isCode (.var .zero))
    (.all R (.imp (isSet (.var .zero)) (tree.iff query)))))))

theorem queries_local : Low.LocalForm queries := by
  have sn : Small N := Or.inl rfl
  have sr : Small R := Or.inr (Or.inl rfl)
  exact ⟨sr,sr,sn,sn,trivial,sr,⟨sn,trivial⟩,
    Low.LocalForm.iff (Low.bounded_local _ _ _) (Low.satisfied_local _ _ _)⟩

theorem holds_queries {C : Chain .recursion} (v : C.Framed false)
    {e : Assignment C.tower []} (a : v.model.TreeQueries) : C.Holds e queries := by
  rw [queries,holds_all]
  intro c
  obtain ⟨B,b⟩ := a (embed C c)
  obtain ⟨w,rfl⟩ := embed_surjective C R B
  refine holds_ex.mpr ⟨w,holds_all.mpr fun i => ?_⟩
  obtain ⟨z,hz,u⟩ := b (embed C i)
  obtain ⟨j,rfl⟩ := embed_surjective C N z
  refine holds_ex.mpr ⟨j,holds_and.mpr ⟨(v.holds_isCode _).mpr hz,holds_all.mpr fun x => ?_⟩⟩
  rw [holds_imp,v.holds_isSet,holds_iff,holds_bounded_in v,v.holds_satisfied]
  · exact u (embed C x)
  exact hz

end Lambda.Henkin.VarTree

namespace Fc.Henkin.VarTree

open Ty Chain

def queries : Form [] :=
  let tree : Form [R,N,N,R,R] :=
    bounded (.var (.there (.there .here))) (.var (.there (.there (.there (.there .here)))))
      (.var .here)
  let query : Form [R,N,N,R,R] :=
    satisfied (.var (.there (.there (.there .here)))) (.var .here) (.var (.there .here))
  .all R (.ex R (.all N (.ex N (.and (isCode (.var .here))
    (.all R (.imp (bit (.var .here)) (tree.iff query)))))))

theorem holds_queries {C : Chain .elementary} (v : C.Framed false)
    {e : Assignment C.tower []} (a : v.model.TreeQueries) : C.Holds e queries := by
  rw [queries,holds_all]
  intro c
  obtain ⟨B,b⟩ := a (embed C c)
  obtain ⟨w,rfl⟩ := v.reals B
  refine holds_ex.mpr ⟨w,holds_all.mpr fun i => ?_⟩
  obtain ⟨z,hz,u⟩ := b (embed C i)
  obtain ⟨j,rfl⟩ := v.numbers z
  refine holds_ex.mpr ⟨j,holds_and.mpr ⟨(v.holds_isCode _).mpr hz,holds_all.mpr fun x => ?_⟩⟩
  rw [holds_imp,v.holds_bit,holds_iff,holds_bounded_in v,v.holds_satisfied]
  · exact u (embed C x)
  exact hz

end Fc.Henkin.VarTree

end Idempotent_Ultrafilters.Higher
