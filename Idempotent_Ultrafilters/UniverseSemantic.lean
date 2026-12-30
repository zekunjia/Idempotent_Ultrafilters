module

public import Idempotent_Ultrafilters.UniverseStrict

/-!
# Nonprovability for arbitrary representations in the membership language

Only truth in the transitive models used as witnesses is needed. In
particular, there is no assumption of provable equivalence between two
sentences expressing the same property in transitive models.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName ZFSyntax

/-- A sentence represents a property of transitive ZF models. -/
def Expresses (P : Set V → Prop) (φ : Formula 0) : Prop :=
  ∀ M : Set V, TransitiveZF M → (φ.sat M Fin.elim0 ↔ P M)

theorem expresses_chosen :
    Expresses DependentChoice Sentences.dc ∧ Expresses InternalChoice Sentences.ac ∧
    Expresses HasFree Strict.nuf ∧ Expresses HasIdempotent Strict.iuf ∧
    Expresses HasWitness Sentences.avoidance :=
  ⟨fun _ h => Sentences.dc_iff h,fun _ h => Sentences.ac_iff h,fun _ h => Strict.nuf_iff h,
    fun _ h => Strict.iuf_iff h,fun _ h => Sentences.avoidance_iff_zf h⟩

variable {M : Set V} {K : V}

/-- The lower model refutes the implication even with dependent choice. -/
theorem not_provable_any (e : StrongLimit M K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) {dc nuf iuf : Formula 0}
    (hd : Expresses DependentChoice dc) (hn : Expresses HasFree nuf)
    (hi : Expresses HasIdempotent iuf) :
    ¬ Provable zf (implies nuf iuf) ∧ ¬ Provable (zf.adjoin dc) (implies nuf iuf) := by
  obtain ⟨A,_,_,_,U,p,_⟩ := e.separation_pair h hm hc
  have bad : ¬ (implies nuf iuf).sat A Fin.elim0 := fun s =>
    p.no_idempotent ((hi A p.lower).mp
      ((sat_implies nuf iuf _).mp s ((hn A p.lower).mpr ⟨U,p.contains,p.free⟩)))
  exact ⟨not_provable_of_countermodel p.lower (zf_holds p.lower) bad,
    not_provable_of_countermodel p.lower
      (Theory.adjoin_iff.mpr ⟨zf_holds p.lower,(hd A p.lower).mpr p.dependent⟩) bad⟩

/-- The constructible countermodel requires no inaccessible cardinal or countability. -/
theorem not_provable_avoidance_any (h : TransitiveZF M) {ac q : Formula 0}
    (ha : Expresses InternalChoice ac) (hq : Expresses HasWitness q) :
    ¬ Provable (zf.adjoin ac) q := by
  obtain ⟨z,cl,_,_,n⟩ := constructible_countermodel h
  exact not_provable_of_countermodel z
    (Theory.adjoin_iff.mpr ⟨zf_holds z,(ha _ z).mpr cl⟩) (fun s => n ((hq _ z).mp s))

/-- The upper model supplies the other direction of independence. -/
theorem independent_any (e : StrongLimit M K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) {ac q : Formula 0}
    (ha : Expresses InternalChoice ac) (hq : Expresses HasWitness q) :
    ¬ Provable (zf.adjoin ac) q ∧ ¬ Provable (zf.adjoin ac) q.neg := by
  obtain ⟨_,B,_,_,_,p,w⟩ := e.separation_pair h hm hc
  exact ⟨not_provable_avoidance_any h ha hq,not_provable_neg_of_model p.upper
    (Theory.adjoin_iff.mpr ⟨zf_holds p.upper,(ha B p.upper).mpr p.choice⟩)
    ((hq B p.upper).mpr w)⟩

end Idempotent_Ultrafilters.Universe
