module

public import Idempotent_Ultrafilters.UniverseEnlarge
public import Idempotent_Ultrafilters.UniverseBase

/-! # Maximality and decisions on the internal algebra -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {F U : Mixed.Family} {T : Set ℕ → Set ℕ}

theorem into_join (hf : FreeBase (reals M) F) (hu : FreeBase (reals M) U)
    (T : Set ℕ → Set ℕ) : F ⊆ joinBase (reals M) F U T :=
  fun B hb => ⟨hf.subset hb,B,hb,_,hu.univ,Set.inter_subset_left⟩

theorem join_base (h : TransitiveZF M) (hf : FreeBase (reals M) F)
    (hu : FreeBase (reals M) U)
    (hi : ∀ A ∈ U, ∀ B ∈ U, T (A ∩ B) ⊆ T A ∩ T B)
    (he : ∀ B ∈ F, ∀ A ∈ U, ¬ B ∩ T A ⊆ ∅) :
    FreeBase (reals M) (joinBase (reals M) F U T) where
  subset := fun _ e => e.1
  univ := into_join hf hu T hf.univ
  empty := fun ⟨_,B,hb,A,ha,e⟩ => he B hb A ha e
  upward := fun ⟨_,B,hb,A,ha,e⟩ hy s => ⟨hy,B,hb,A,ha,e.trans s⟩
  inter := by
    rintro X Y ⟨hx,B,hb,A,ha,e⟩ ⟨hy,C,hc,D,hd,f⟩
    refine ⟨inter_mem_reals h hx hy,_,hf.inter hb hc,_,hu.inter ha hd,?_⟩
    intro n hn
    obtain ⟨h1,h2⟩ := hi A ha D hd hn.2
    exact ⟨e ⟨hn.1.1,h1⟩,f ⟨hn.1.2,h2⟩⟩
  tails := fun n => into_join hf hu T (hf.tails n)

def MaximalBase (M : Set V) (F : Mixed.Family) :=
  ∀ G, family G ∈ M → FreeBase (reals M) G → F ⊆ G → G ⊆ F

theorem decide (h : TransitiveZF M) (hm : family F ∈ M) (hf : FreeBase (reals M) F)
    (hx : MaximalBase M F) : Mixed.FreeOn (reals M) F := by
  apply hf.freeOn
  intro A ha
  by_cases e : Aᶜ ∈ F
  · exact Or.inr e
  have hd (B) (hb : B ∈ F) (C : Set ℕ) (_ : C ∈ F) : ¬ B ∩ A ⊆ ∅ :=
    fun he => e (hf.upward hb (compl_mem_reals h ha) (fun _ hn hA => he ⟨hn,hA⟩))
  have ht := join_mem h hm hm (fun _ => A) (fun _ => Term.param ha)
  have hg := join_base (T := fun _ => A) h hf hf
    (fun _ _ _ _ _ hn => ⟨hn,hn⟩) hd
  exact Or.inl (hx _ ht hg (into_join hf hf _) ⟨ha,_,hf.univ,_,hf.univ,Set.inter_subset_right⟩)

end Idempotent_Ultrafilters.Universe
