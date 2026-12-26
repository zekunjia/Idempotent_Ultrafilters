module

public import Idempotent_Ultrafilters.MixedDomainLayer
public import Idempotent_Ultrafilters.FragmentChoice

/-!
# Small transitive witnesses over ZF

For parameter-free fragment requirements, the small model can be
constructed entirely inside the constructible inner universe. The
enumerating graph remains a witness of smallness in the larger domain.
This use of choice in the inner model imposes no choice principle on
the ambient transitive ZF model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Fragment RelativeL

theorem SmallSet.upward {M N : Set V} {A : V} (s : SmallSet M A) (u : M ⊆ N) :
    SmallSet N A := by
  obtain ⟨f,mf,hf,p⟩ := s
  exact ⟨f,u mf,hf,p⟩

theorem MixedDomain.reflect_small {M : Set V} (h : TransitiveZF M) (dc : DependentChoice M)
    {P : Set V → Prop} (p : ∀ᶠ N in fragments, P N) :
    ∃ D ∈ M, SmallSet M D ∧ D.IsTransitive ∧ (∀ i, nat i ∈ D) ∧ P {z | z ∈ D} := by
  obtain ⟨φ,m,s⟩ := p
  have v : real Set.univ ∈ M := by
    rw [show real Set.univ = ZFSet.omega from ZFSet.ext fun y => by simp [mem_real_iff,mem_omega]]
    exact h.infinity
  have t (N) (v : Env 2) : (subst φ Fin.elim0).sat N v ↔ φ.sat N Fin.elim0 := by
    rw [sat_subst,show v ∘ Fin.elim0 = (Fin.elim0 : Env 0) from Subsingleton.elim _ _]
  obtain ⟨D,md,tr,sm,num,_,_,e⟩ := count_reflect h dc v v (subst φ Fin.elim0)
    ((t M _).mpr (m M h))
  exact ⟨D,md,sm,tr,num,s _ (fun _ _ hx hy => tr.mem_trans hy hx) ((t _ _).mp e)⟩

theorem MixedDomain.reflect_small_zf {M : Set V} (h : TransitiveZF M)
    {P : Set V → Prop} (p : ∀ᶠ N in fragments, P N) :
    ∃ D ∈ M, SmallSet M D ∧ D.IsTransitive ∧ (∀ i, nat i ∈ D) ∧ P {z | z ∈ D} := by
  have tr : (∅ : V).IsTransitive := by intro _ e; simp at e
  have z := build_zf h h.empty tr
  have c := constructible_choice z (constructible_fixed h)
  have u := build_sub h h.empty
  obtain ⟨D,m,s,t,n,q⟩ := reflect_small z (c.dependentChoice z) p
  exact ⟨D,u m,s.upward u,t,n,q⟩

end Idempotent_Ultrafilters.Universe
