module

public import Idempotent_Ultrafilters.RelCoreTreeBase
public import Idempotent_Ultrafilters.RelFrontCompact
public import Idempotent_Ultrafilters.UniverseEllis

/-!
# Compact projection of an internal binary coordinate

Given a relatively closed relation on three reals, choose witnesses for
longer and longer approximations of the first two reals inside the model.
A coordinatewise limit in an internal free ultrafilter recovers the
forgotten real. The resulting closed relation has a binary tree code.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

def TripleTest (M : Set V) (P : Set ℕ → Set ℕ → Set ℕ → Prop) : Prop :=
  ∀ {l : ℕ} {a r u : Env l → Set ℕ}, RealTerm M a → RealTerm M r → RealTerm M u →
    Definable M fun v => P (a v) (r v) (u v)

/-- Every joint initial segment has a realization in the model. -/
def Approximated (M : Set V) (P : Set ℕ → Set ℕ → Set ℕ → Prop) (A R U : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ B ∈ reals M, ∃ S ∈ reals M, ∃ W ∈ reals M, P B S W ∧
    ∀ i < n, (i ∈ B ↔ i ∈ A) ∧ (i ∈ S ↔ i ∈ R) ∧ (i ∈ W ↔ i ∈ U)

variable {M : Set V} {P : Set ℕ → Set ℕ → Set ℕ → Prop}

private theorem compact_projection (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : TripleTest M P)
    (hcl : ∀ A ∈ reals M, ∀ R ∈ reals M, ∀ U ∈ reals M, Approximated M P A R U → P A R U) :
    Analytic.PrefixClosed M (fun A R _ => ∃ U ∈ reals M, P A R U) := by
  intro A ha R hr _ _ ap
  let Q (n : ℕ) (W : Set ℕ) := ∃ B ∈ reals M, ∃ S ∈ reals M, P B S W ∧
    coreNode B S n = coreNode A R n
  have qd : Definable M (fun v : Env 2 => Q (num (v 0)) (asReal (v 1))) := by
    unfold Q
    apply exReal h
    apply exReal h
    have n := ((first M 1).num h).lift.lift
    have w := ((Term.var M (1 : Fin 2)).toReal h).weaken.weaken
    have b := ((first M 2).toReal h).weaken
    have s := (first M 3).toReal h
    have a : RealTerm M (fun _ : Env 4 => A) := Term.param ha
    have r : RealTerm M (fun _ : Env 4 => R) := Term.param hr
    exact (hd b s w).and ((coreNode_term h b s n).eq (coreNode_term h a r n))
  have total (n : ℕ) : ∃ W ∈ reals M, Q n W := by
    obtain ⟨B,hB,S,hS,_,_,⟨W,hW,e⟩,eq⟩ := ap n
    exact ⟨W,hW,B,hB,S,hS,e,coreNode_eq.mpr fun i hi => ⟨(eq i hi).1,(eq i hi).2.1⟩⟩
  obtain ⟨W,wW,hw⟩ := choose_rows h (hc.dependentChoice h) qd total
  obtain ⟨F,wF,hF,_⟩ := tail_base h
  obtain ⟨p,wp,_,_,hp⟩ := Universe.extend h (hc.picks h) wF hF
  obtain ⟨U,hu,left,right⟩ := Front.bit_limit h hp wp wW
  refine ⟨U,hu,hcl A ha R hr U hu ?_⟩
  intro n
  have big := Pure.finite_intersection hp (finite_Iio n) (fun i => {m | i ∈ W m ↔ i ∈ U})
    (by
      intro i _
      by_cases hi : i ∈ U
      · simpa only [hi,iff_true] using right i hi
      · simpa only [hi,iff_false] using left i hi)
  obtain ⟨m,hm,eq⟩ := free_disjoint hp (Pure.tail h hp n) big
  obtain ⟨B,hB,S,hS,e,pref⟩ := hw m
  refine ⟨B,hB,S,hS,W m,?_,e,fun i hi => ?_⟩
  · exact h.transitive (Fusion.range_mem h wW) (ZFSet.mem_range.mpr ⟨m,rfl⟩)
  · have d := coreNode_eq.mp pref i (lt_trans hi hm)
    exact ⟨d.1,d.2,eq i hi⟩

/-- Both the exact internal projection and approximability of external triples
are witnessed by a single code built in the model. -/
theorem project_tree (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : TripleTest M P)
    (hcl : ∀ A ∈ reals M, ∀ R ∈ reals M, ∀ U ∈ reals M, Approximated M P A R U → P A R U) :
    ∃ T ∈ M, (∀ A ∈ reals M, ∀ R ∈ reals M, Branch T A R ↔ ∃ U ∈ reals M, P A R U) ∧
      ∀ A R U, Approximated M P A R U → Branch T A R := by
  have d : Analytic.Internal M (fun A R _ => ∃ U ∈ reals M, P A R U) := by
    apply Analytic.internal_of_decode h
    intro l a r _ ha hr _
    apply exReal h
    exact hd ha.weaken hr.weaken ((first M l).toReal h)
  obtain ⟨T,wt,et⟩ := Analytic.represent h d (compact_projection h hc hd hcl)
  have mid : Unary M id := fun i => i
  have eq (A) (ha : A ∈ reals M) (R) (hr : R ∈ reals M) :
      Branch T A R ↔ ∃ U ∈ reals M, P A R U :=
    et A ha R hr id (mid.graph_mem h)
  refine ⟨T,wt,eq,?_⟩
  intro A R U e n
  obtain ⟨B,hB,S,hS,W,hW,pw,pref⟩ := e n
  rw [← coreNode_eq.mpr (fun i hi => ⟨(pref i hi).1,(pref i hi).2.1⟩)]
  exact (eq B hB S hS).mpr ⟨W,hW,pw⟩ n

end Idempotent_Ultrafilters.Universe.Rel.Profile
