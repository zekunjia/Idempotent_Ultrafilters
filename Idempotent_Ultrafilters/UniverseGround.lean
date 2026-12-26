module

public import Idempotent_Ultrafilters.FragmentGround
public import Idempotent_Ultrafilters.StrongDescent
public import Idempotent_Ultrafilters.UniverseIndependence

/-!
# Ground theories and countable transitive models

The large-cardinal hypothesis and constructibility are sentences of
the same membership language as the separation conclusions. Countability
and transitivity of a model are external conditions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL

variable {M : Set V}

namespace Sentences

noncomputable def inaccessible : Formula 0 := Classical.choose Fragment.inaccessible_sentence
noncomputable def constructible : Formula 0 := Classical.choose Fragment.constructible_sentence

theorem inaccessible_iff (h : TransitiveZF M) :
    inaccessible.sat M Fin.elim0 ↔ ∃ K, StrongLimit M K :=
  (Classical.choose_spec Fragment.inaccessible_sentence M h).symm

theorem constructible_iff (h : TransitiveZF M) :
    constructible.sat M Fin.elim0 ↔ build M ∅ = M :=
  (Classical.choose_spec Fragment.constructible_sentence M h).symm

end Sentences

open Sentences ZFSyntax

noncomputable def zfcInaccessible : Theory := zfc.adjoin inaccessible
noncomputable def zfcGround : Theory := zfcInaccessible.adjoin constructible

theorem zfcInaccessible_iff (tr : Fragment.Down M) :
    zfcInaccessible.Holds M ↔ TransitiveZF M ∧ InternalChoice M ∧ ∃ K, StrongLimit M K := by
  rw [zfcInaccessible,Theory.adjoin_iff,zfc_iff tr]
  exact ⟨fun ⟨⟨z,c⟩,p⟩ => ⟨z,c,(inaccessible_iff z).mp p⟩,
    fun ⟨z,c,k⟩ => ⟨⟨z,c⟩,(inaccessible_iff z).mpr k⟩⟩

theorem zfcGround_iff (tr : Fragment.Down M) :
    zfcGround.Holds M ↔ TransitiveZF M ∧ InternalChoice M ∧ build M ∅ = M ∧
      ∃ K, StrongLimit M K := by
  rw [zfcGround,Theory.adjoin_iff,zfcInaccessible_iff tr]
  exact ⟨fun ⟨⟨z,c,k⟩,p⟩ => ⟨z,c,(constructible_iff z).mp p,k⟩,
    fun ⟨z,c,l,k⟩ => ⟨⟨z,c,k⟩,(constructible_iff z).mpr l⟩⟩

def Theory.HasCTM (T : Theory) := ∃ M : Set V,
  M.Nonempty ∧ M.Countable ∧ Fragment.Down M ∧ T.Holds M

variable {T : Theory}

theorem Theory.HasCTM.consistent (t : T.HasCTM) : T.Consistent := by
  obtain ⟨M,ne,_,_,s⟩ := t
  rintro ⟨q,d,e⟩
  exact e.sound_nonempty ne s (d.sound_nonempty ne s)

theorem Theory.Holds.ctm (t : T.Holds M) (h : TransitiveZF M) (c : M.Countable) :
    T.HasCTM :=
  ⟨M,⟨_,h.infinity⟩,c,fun _ _ => h.transitive,t⟩

theorem ground_ctm_iff : zfcGround.HasCTM ↔ zfcInaccessible.HasCTM := by
  constructor
  · rintro ⟨M,ne,c,d,t⟩
    exact ⟨M,ne,c,d,(Theory.adjoin_iff.mp t).1⟩
  · rintro ⟨M,_,c,d,t⟩
    obtain ⟨h,_,K,e⟩ := (zfcInaccessible_iff d).mp t
    obtain ⟨z,ac,l,_,_⟩ := constructible_countermodel h
    have tr : Fragment.Down (build M ∅) := fun _ _ => z.transitive
    exact ((zfcGround_iff tr).mpr ⟨z,ac,l,K,e.constructible h⟩).ctm z
      (c.mono (build_sub h h.empty))

theorem independence_of_ground (e : zfcGround.HasCTM) :
    ¬ Provable zfdc (implies nuf iuf) ∧
      ¬ Provable zfc avoidance ∧ ¬ Provable zfc avoidance.neg := by
  obtain ⟨M,_,c,d,t⟩ := e
  obtain ⟨h,a,_,K,r⟩ := (zfcGround_iff d).mp t
  exact r.independence h c a

end Idempotent_Ultrafilters.Universe
