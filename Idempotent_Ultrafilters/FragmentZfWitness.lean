module

public import Idempotent_Ultrafilters.FragmentDescription
public import Idempotent_Ultrafilters.UniverseTransfer

/-!
# Parameter-free mixed avoidance in transitive ZF models

A single internally enumerable auxiliary domain suffices to translate
every mixed formula, for every free parameter and every output family.
The auxiliary domain is chosen before the parameters, not by reflecting
a formula containing the parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL

variable {M : Set V} {W A : Mixed.Family}

namespace Fragment

open MixedDomain

def Qualifies (M : Set V) (w : V) : Prop :=
  (∃ W, family W = w ∧ Mixed.FreeOn (reals M) W) ∧
    ¬ ∃ x ∈ M, (∃ A, family A = x ∧ Mixed.FreeOn (reals M) A ∧
      Mixed.IdempotentOn (reals M) A) ∧ Reports M w x

theorem qualifies {n : ℕ} {f : Env n → V} (t : Expr f) : Test fun M v => Qualifies M (f v) := by
  unfold Qualifies
  apply (freeOn t).and
  apply Test.neg
  apply exValue
  exact (freeIdempotent (top n)).and (reports t.weaken (top n))

theorem reports_family_iff (h : TransitiveZF M) (mw : family W ∈ M)
    (w : Mixed.FreeOn (reals M) W) (sub : A ⊆ reals M) :
    Reports M (family W) (family A) ↔ Mixed.DefinableOn (reals M) W A :=
  (reports_iff h mw).trans (MixedDomain.described_iff_zf h mw w sub)

theorem qualifies_iff_zf (h : TransitiveZF M) {w : V} (mw : w ∈ M) :
    Qualifies M w ↔ ∃ W, family W = w ∧ Mixed.FreeOn (reals M) W ∧
      Mixed.AvoidsOn (reals M) W := by
  constructor
  · rintro ⟨⟨W,rfl,f⟩,d⟩
    exact ⟨W,rfl,f,fun A g i e =>
      d ⟨_,comprehension h mw e,⟨A,rfl,g,i⟩,(reports_family_iff h mw f g.subset).mpr e⟩⟩
  · rintro ⟨W,rfl,f,p⟩
    refine ⟨⟨W,rfl,f⟩,?_⟩
    rintro ⟨_,_,⟨A,rfl,g,i⟩,e⟩
    exact p A g i ((reports_family_iff h mw f g.subset).mp e)

theorem witness_sentence_zf :
    ∃ φ : Formula 0, ∀ M, TransitiveZF M → (HasWitness M ↔ φ.sat M Fin.elim0) := by
  obtain ⟨φ,e⟩ := Test.sentence (exValue (fun M (_ : Env 0) w => Qualifies M w) (qualifies (top 0)))
  refine ⟨φ,fun M h => Iff.trans ?_ (e M h)⟩
  constructor
  · rintro ⟨W,m,f,p⟩
    exact ⟨_,m,(qualifies_iff_zf h m).mpr ⟨W,rfl,f,p⟩⟩
  · rintro ⟨w,m,a⟩
    obtain ⟨W,rfl,f,p⟩ := (qualifies_iff_zf h m).mp a
    exact ⟨W,m,f,p⟩

end Fragment

end Idempotent_Ultrafilters.Universe
