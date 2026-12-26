module

public import Idempotent_Ultrafilters.RelSignedClass

/-! # Exclusive signs and the obstruction to dense paired hits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

open Words Analytic
open scoped symmDiff Classical

variable {M : Set V} {F : Words.Family} {K : Bool → V}
  {A B D R S X Y : Set ℕ} {b c : Bool}

theorem Hit.array_cases (a : Hit M K A X) (h : TransitiveZF M)
    (int : Arrays.Internal M F) (tot : Arrays.Total M F) (co : Coherent F)
    (u : ArraySound M K F) :
    ∃ Y ∈ reals M, Y ⊆ X ∧ Y.Infinite ∧
      (Projects M (Join K) A Y ∨ SoundOn F (Arrays.mask A) false Y) := by
  obtain ⟨b,c,U,mu,V',mv,R,mr,S,ms,eu,ev,rfl,Y,my,yx,yi,t⟩ := a
  obtain ⟨k,mk,cv⟩ := cutoff_exists h mr ms my t
  refine ⟨Y,my,yx,yi,?_⟩
  by_cases same : b = c
  · subst c
    right
    simpa using u.both h int tot co mu mv mr ms eu ev my yi cv
  left
  have ordered : ∃ P ∈ reals M, ∃ Q ∈ reals M, ∃ L ∈ reals M, ∃ J ∈ reals M,
      RelWitness K false P L ∧ RelWitness K true Q J ∧
      P ∆ Q = U ∆ V' ∧ Covers L J Y k := by
    cases b <;> cases c
    · exact (same rfl).elim
    · exact ⟨_,mu,_,mv,_,mr,_,ms,eu,ev,rfl,cv⟩
    · exact ⟨_,mv,_,mu,_,ms,_,mr,ev,eu,symmDiff_comm _ _,fun i m e l => (cv i m e l).symm⟩
    · exact (same rfl).elim
  obtain ⟨P,mp,Q,mq,L,ml,J,mj,p⟩ := ordered
  obtain ⟨z,mz,p0,p1,p2,p3,p4⟩ := pack h mp mq ml mj mk
  exact ⟨z,mz,by simpa only [Join,p0,p1,p2,p3,p4] using p⟩

theorem ArraySound.no_hits (u : ArraySound M K F)
    (h : TransitiveZF M) (hm : M.Countable) (hc : InternalChoice M)
    (int : Arrays.Internal M F) (tot : Arrays.Total M F) (co : Coherent F)
    (md : D ∈ reals M) (di : D.Infinite)
    (mk : ∀ b, K b ∈ M) (cl : ∀ b, Closed M K b)
    (hits : ∀ A ∈ reals M, ∀ X ∈ reals M, X ⊆ D → X.Infinite → Hit M K A X) : False := by
  refine Arrays.no_dense_analytic h hm hc int tot co md di
    (join_internal h mk) (join_closed h cl)
    (fun _ _ _ my yi => u.positive h int tot co my yi) ?_
  intro A ma X mx sub xi
  exact (hits A ma X mx sub xi).array_cases h int tot co u

end Idempotent_Ultrafilters.Universe.Rel.Profile
