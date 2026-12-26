module

public import Idempotent_Ultrafilters.UniverseTransfer
public import Idempotent_Ultrafilters.DefinableBasis

/-!
# Parameter-free definitions on the real sort of a transitive universe

A formula with just its input set free and no family predicate has the
same meaning with every interpretation of that predicate. Its extension
is available by separation, even if there is no ultrafilter in the
universe to use as a parameter. Consequently a parameter-free definition
of a free idempotent rules out all avoidance witnesses, including ones
added in any extension with the same reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Mixed

variable {n r : ℕ} {S D : Family}

/-- Independence holds also for a restricted range of the set quantifiers. -/
theorem Formula.independentOn {φ : Formula n r} (hp : φ.Plain)
    (S w w' : Family) (v : Tuple n r) : φ.evalOn S w v ↔ φ.evalOn S w' v := by
  induction φ with
  | atom => exact Iff.rfl
  | query => exact False.elim hp
  | neg _ ih => exact not_congr (ih hp v)
  | conj _ _ ih jh => exact and_congr (ih hp.1 v) (jh hp.2 v)
  | exNat _ ih => exact exists_congr fun k => ih hp (push k v.1,v.2)
  | exSet _ ih =>
    exact exists_congr fun X => and_congr Iff.rfl (ih hp (v.1,push X v.2))

/-- All quantifiers over sets, as well as the input, range over S. -/
def ParameterFreeOn (S D : Family) : Prop :=
  ∃ φ : Formula 0 1, φ.Plain ∧
    D = {X ∈ S | φ.evalOn S ∅ (Fin.elim0,push X Fin.elim0)}

theorem ParameterFreeOn.definable (hd : ParameterFreeOn S D) (w : Family) :
    DefinableOn S w D := by
  obtain ⟨φ,hp,rfl⟩ := hd
  refine ⟨0,0,φ,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,?_⟩
  ext X
  exact and_congr Iff.rfl (Formula.independentOn hp S ∅ w (Fin.elim0,push X Fin.elim0))

theorem parameterFreeOn_univ : ParameterFreeOn Set.univ D ↔ ParameterFree D := by
  simp [ParameterFreeOn,ParameterFree,Formula.evalOn_univ]

theorem ParameterFreeOn.refutes (hd : ParameterFreeOn S D) (hf : FreeOn S D)
    (hi : IdempotentOn S D) (w : Family) : ¬ AvoidsOn S w :=
  fun ha => ha D hf hi (hd.definable w)

theorem no_witness_on (hf : FreeOn S D) (hi : IdempotentOn S D) (hd : ParameterFreeOn S D) :
    ¬ ∃ w, FreeOn S w ∧ AvoidsOn S w :=
  fun ⟨w,_,ha⟩ => hd.refutes hf hi w ha

end Idempotent_Ultrafilters.Mixed

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V} {D : Mixed.Family}

/-- The family code of a parameter-free definition is in the universe.
The internal power set of omega serves as a dummy predicate. -/
theorem plain_mem (hM : TransitiveZF M) (hd : Mixed.ParameterFreeOn (reals M) D) :
    family D ∈ M :=
  comprehension hM (reals_mem hM) (hd.definable _)

/-- The same family exists in both universes, with exactly the same
formula and the same interpretation on every input in their real sort. -/
theorem plain_preserved (hM : TransitiveZF M) (hN : TransitiveZF N)
    (he : reals M = reals N) (hd : Mixed.ParameterFreeOn (reals M) D) :
    family D ∈ M ∧ family D ∈ N ∧ Mixed.ParameterFreeOn (reals N) D :=
  ⟨plain_mem hM hd,plain_mem hN (he ▸ hd),he ▸ hd⟩

def HasPlainIdempotent (M : Set V) : Prop :=
  ∃ D, family D ∈ M ∧ Mixed.FreeOn (reals M) D ∧ Mixed.IdempotentOn (reals M) D ∧
    Mixed.ParameterFreeOn (reals M) D

theorem plain_idempotent_iff (hM : TransitiveZF M) :
    HasPlainIdempotent M ↔
      ∃ D, Mixed.FreeOn (reals M) D ∧ Mixed.IdempotentOn (reals M) D ∧
        Mixed.ParameterFreeOn (reals M) D :=
  ⟨fun ⟨D,_,h⟩ => ⟨D,h⟩,fun ⟨D,h⟩ => ⟨D,plain_mem hM h.2.2,h⟩⟩

theorem HasPlainIdempotent.hasIdempotent (h : HasPlainIdempotent M) : HasIdempotent M := by
  obtain ⟨D,hD,hf,hi,_⟩ := h
  exact ⟨D,hD,hf,hi⟩

/-- Inclusion of the universes is not needed for this absoluteness:
separation in each suffices. -/
theorem plain_absolute (hM : TransitiveZF M) (hN : TransitiveZF N)
    (he : reals M = reals N) : HasPlainIdempotent M ↔ HasPlainIdempotent N := by
  rw [plain_idempotent_iff hM,plain_idempotent_iff hN,he]

theorem HasPlainIdempotent.no_witness (h : HasPlainIdempotent M) : ¬ HasWitness M := by
  obtain ⟨D,_,hf,hi,hd⟩ := h
  exact fun ⟨w,_,_,ha⟩ => hd.refutes hf hi w ha

theorem plain_no_witness (hf : Mixed.FreeOn (reals M) D) (hi : Mixed.IdempotentOn (reals M) D)
    (hd : Mixed.ParameterFreeOn (reals M) D) : ¬ HasWitness M :=
  fun ⟨w,_,_,ha⟩ => hd.refutes hf hi w ha

/-- No new avoidance witness can appear even when new families of sets
of numbers appear. This direction needs no closure assumptions on N. -/
theorem HasPlainIdempotent.transfer (h : HasPlainIdempotent M)
    (hsub : M ⊆ N) (he : reals M = reals N) :
    HasPlainIdempotent N ∧ ¬ HasWitness N := by
  obtain ⟨D,hm,hf,hi,hd⟩ := h
  have hn : HasPlainIdempotent N := ⟨D,hsub hm,he ▸ hf,he ▸ hi,he ▸ hd⟩
  exact ⟨hn,hn.no_witness⟩

/-- In the opposite situation every new free idempotent lacks even a
definition with any old family as predicate, allowing all real parameters. -/
theorem not_defined_from_old (hM : TransitiveZF M) (he : reals M = reals N)
    (hn : ¬ HasIdempotent M) (hf : Mixed.FreeOn (reals N) D)
    (hi : Mixed.IdempotentOn (reals N) D) :
    ¬ Mixed.ParameterFreeOn (reals N) D ∧
      ∀ w, family w ∈ M → ¬ Mixed.DefinableOn (reals N) w D := by
  have hx (w) (hw : family w ∈ M) (hd : Mixed.DefinableOn (reals N) w D) : False :=
    hn ⟨D,comprehension hM hw (he.symm ▸ hd),he.symm ▸ hf,he.symm ▸ hi⟩
  exact ⟨fun hd => hx _ (reals_mem hM) (hd.definable _),hx⟩

/-- For a full real sort, a parameter-free short well-order supplies
the required idempotent. No assertion about restricted well-orders is
inferred from the full-domain construction. -/
theorem plain_of_short (hM : TransitiveZF M) (he : reals M = Set.univ)
    {R : Bases.OrderRel} (h : Bases.Short R) (hr : Mixed.PlainOrder R) :
    HasPlainIdempotent M := by
  obtain ⟨U,hf,hi,hd⟩ := h.definable_idempotent hr
  rw [plain_idempotent_iff hM,he]
  exact ⟨Mixed.members U,Mixed.freeOn_members.mpr hf,Mixed.idempotentOn_members.mpr hi,
    Mixed.parameterFreeOn_univ.mpr hd⟩

theorem no_witness_of_short (he : reals M = Set.univ) {R : Bases.OrderRel}
    (h : Bases.Short R) (hr : Mixed.PlainOrder R) : ¬ HasWitness M := by
  rintro ⟨w,_,hf,ha⟩
  rw [he] at hf ha
  obtain ⟨U,hU,rfl⟩ := Mixed.freeOn_univ.mp hf
  exact h.no_witness hr ⟨U,hU,Mixed.avoidsOn_members.mp ha⟩

end Idempotent_Ultrafilters.Universe
