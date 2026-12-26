module

public import Idempotent_Ultrafilters.TwoStep

/-!
# Avoidance across two transitive universes with the same real sort

`AvoidancePair` records only the hypotheses for the mixed-language separation.
It does not fix a particular old ultrafilter or require either a well-order
of the reals or a particular forcing. The methods `old` and `new` apply to
*every* eligible family; `both` exhibits the two different behaviours
simultaneously. The formula in `NewIdempotent.query` has just its input
slot, without any number or set parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V} {U D : Mixed.Family}

/-- Structural data sufficient for the transfer, independent of how the
two universes were obtained. -/
structure AvoidancePair (M N : Set V) : Prop where
  lower : TransitiveZF M
  upper : TransitiveZF N
  includes : M ⊆ N
  reals_eq : reals M = reals N
  has_free : HasFree M
  no_idempotent : ¬ HasIdempotent M
  has_idempotent : HasIdempotent N

/-- One and the same family witnesses avoidance in each universe. -/
structure OldWitness (M N : Set V) (U : Mixed.Family) : Prop where
  old_mem : family U ∈ M
  new_mem : family U ∈ N
  old_free : Mixed.FreeOn (reals M) U
  new_free : Mixed.FreeOn (reals N) U
  old_avoids : Mixed.AvoidsOn (reals M) U
  new_avoids : Mixed.AvoidsOn (reals N) U
  not_idempotent : ¬ Mixed.IdempotentOn (reals N) U

/-- A free idempotent is absent from the lower universe. It cannot be
defined from any old predicate, even with number and real parameters,
but its own predicate defines it by a single query. -/
structure NewIdempotent (M N : Set V) (D : Mixed.Family) : Prop where
  mem : family D ∈ N
  free : Mixed.FreeOn (reals N) D
  idempotent : Mixed.IdempotentOn (reals N) D
  outside : family D ∉ M
  fails : ¬ Mixed.AvoidsOn (reals N) D
  not_plain : ¬ Mixed.ParameterFreeOn (reals N) D
  not_old : ∀ w, family w ∈ M → ¬ Mixed.DefinableOn (reals N) w D
  self : Mixed.DefinableOn (reals N) D D
  query : ∀ X ∈ reals N, (Mixed.Formula.query 0 : Mixed.Formula 0 1).evalOn
    (reals N) D (Fin.elim0, Mixed.push X Fin.elim0) ↔ X ∈ D

/-- Internal choice suffices to supply the upper idempotent. -/
theorem AvoidancePair.of_choice (hM : TransitiveZF M) (hN : TransitiveZF N)
    (sub : M ⊆ N) (same : reals M = reals N) (hf : HasFree M)
    (hn : ¬ HasIdempotent M) (hc : InternalChoice N) : AvoidancePair M N :=
  ⟨hM,hN,sub,same,hf,hn,hc.idempotent hN⟩

/-- Every old free ultrafilter, not just one designated witness, transfers. -/
theorem AvoidancePair.old (p : AvoidancePair M N) (hw : family U ∈ M)
    (hf : Mixed.FreeOn (reals M) U) : OldWitness M N U := by
  obtain ⟨hw',hf',hm,hn⟩ := transfer p.lower p.includes p.reals_eq p.no_idempotent hw hf
  exact ⟨hw,hw',hf,hf',hm,hn,fun hi => Mixed.self_fails_on hf' hi hn⟩

/-- Every upper free idempotent is new and refutes its own avoidance. -/
theorem AvoidancePair.new (p : AvoidancePair M N) (hd : family D ∈ N)
    (hf : Mixed.FreeOn (reals N) D) (hi : Mixed.IdempotentOn (reals N) D) :
    NewIdempotent M N D := by
  obtain ⟨hout,ha⟩ := (contrast p.lower p.includes p.reals_eq p.no_idempotent
    p.has_free).2 D hd hf hi
  obtain ⟨hp,hw⟩ := not_defined_from_old p.lower p.reals_eq p.no_idempotent hf hi
  exact ⟨hd,hf,hi,hout,ha,hp,hw,Mixed.self_definable_on hf.subset,fun _ _ => Iff.rfl⟩

/-- Both universes have witnesses. In the larger one, avoidance and
failure of avoidance are simultaneously realized by distinct families. -/
theorem AvoidancePair.both (p : AvoidancePair M N) :
    HasWitness M ∧ HasWitness N ∧
      ∃ U D, OldWitness M N U ∧ NewIdempotent M N D ∧ U ≠ D := by
  obtain ⟨U,hw,hf⟩ := p.has_free
  obtain ⟨D,hd,hg,hi⟩ := p.has_idempotent
  have u := p.old hw hf
  have d := p.new hd hg hi
  exact ⟨⟨U,hw,hf,u.old_avoids⟩,⟨U,u.new_mem,u.new_free,u.new_avoids⟩,
    U,D,u,d,fun e => d.outside (e ▸ hw)⟩

/-- Forget the additional structure and distinguished witness. -/
theorem SeparationPair.avoidance (p : SeparationPair M N U) : AvoidancePair M N :=
  ⟨p.lower,p.upper,p.includes,p.reals_eq,⟨U,p.contains,p.free⟩,
    p.no_idempotent,p.has_idempotent⟩

/-- Adding the structural hypotheses recovers the stronger certificate
with an arbitrary choice of old free ultrafilter. -/
theorem AvoidancePair.separation (p : AvoidancePair M N)
    (ho : ∀ x : V, x.IsOrdinal → (x ∈ N ↔ x ∈ M)) (hd : DependentChoice M)
    (hl : ¬ OrdersReals M) (hc : InternalChoice N) (ch : ContinuumHypothesis N)
    (hu : family U ∈ M) (hf : Mixed.FreeOn (reals M) U) : SeparationPair M N U := by
  refine ⟨p.lower,p.upper,p.includes,p.reals_eq,ho,hd,hl,hc,ch,hu,hf,
    p.no_idempotent,p.has_idempotent,(p.old hu hf).new_avoids,?_⟩
  intro D m f i
  have d := p.new m f i
  exact ⟨d.outside,d.fails,d.not_plain,d.not_old⟩

/-- The stronger structural conclusion also holds for every old free
ultrafilter, without changing either universe. -/
theorem SeparationPair.repoint (p : SeparationPair M N U)
    (hd : family D ∈ M) (hf : Mixed.FreeOn (reals M) D) : SeparationPair M N D :=
  p.avoidance.separation p.ordinals_eq p.dependent p.no_order p.choice p.continuum hd hf

end Idempotent_Ultrafilters.Universe
