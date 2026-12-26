module

public import Idempotent_Ultrafilters.RawSymmetry
public import Idempotent_Ultrafilters.UniverseProduct

/-! # Ground traces of predicates in homogeneous extensions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Site

variable {P : Type} [Preorder P] (S : Site M P) {G : Set P}

theorem weak_decides (h : TransitiveZF M) (hm : M.Countable) (hw : S.WeakHomogeneous)
    (hg : S.GroundGeneric G) {n : ℕ} (φ : Formula n) {a : Env n} (ha : ∀ i, a i ∈ M) :
    φ.sat (S.ext G) a ↔ ∃ p ∈ S.carrier, S.evaluate φ (fun i => S.standard (a i)) p := by
  constructor
  · intro ht
    obtain ⟨p,_,hp⟩ := (S.standard_truth h hg φ ha).mp ht
    exact ⟨_,S.point p,hp⟩
  · rintro ⟨z,hz,he⟩
    obtain ⟨p,rfl⟩ := (S.elements z).mp hz
    obtain ⟨H,hh,hp,_⟩ := S.generic_exists h hm p
    exact (S.weak_truth h hm hw hh hg φ ha).mp
      ((S.standard_truth h hh φ ha).mpr ⟨p,hp,he⟩)

theorem weak_predicate (h : TransitiveZF M) (hm : M.Countable) (hw : S.WeakHomogeneous)
    (hg : S.GroundGeneric G) {n k : ℕ} (φ : Formula n) {a : Env k → Env n}
    (ha : ∀ i, Term M (fun v => a v i)) :
    Definable M (fun v => φ.sat (S.ext G) (a v)) := by
  have hd : Definable M (fun v => ∃ p ∈ S.carrier,
      S.evaluate φ (fun i => S.standard (a v i)) p) := by
    apply Tower.bex h (Term.param S.inside)
    exact S.evaluate_def h φ (first M k) (fun i => S.standard_term h (ha i).weaken)
  exact hd.congr fun v hv =>
    (S.weak_decides h hm hw hg φ (a := a v) (fun i => (ha i).closed v hv)).symm

theorem weak_trace (h : TransitiveZF M) (hm : M.Countable) (hw : S.WeakHomogeneous)
    (hg : S.GroundGeneric G) {a : V} (ha : a ∈ M) (φ : Formula 2) :
    family {A ∈ reals M | φ.sat (S.ext G) (args a (real A))} ∈ M := by
  apply byRule h
  apply S.weak_predicate h hm hw hg φ
  intro i
  cases i using Fin.cases with
  | zero => exact (first M 0).toReal h
  | succ i => simpa only [args,Fin.cons_succ] using Term.param (n := 1) ha

theorem weak_separation (h : TransitiveZF M) (hm : M.Countable) (hw : S.WeakHomogeneous)
    (hg : S.GroundGeneric G) {a B : V} (ha : a ∈ M) (hb : B ∈ M) (φ : Formula 2) :
    ∃ Y ∈ M, ∀ x, x ∈ Y ↔ x ∈ B ∧ φ.sat (S.ext G) (args a x) := by
  have hd : Definable M (fun v : Env 1 => φ.sat (S.ext G) (args a (v 0))) := by
    apply S.weak_predicate h hm hw hg φ
    intro i
    cases i using Fin.cases with
    | zero => exact first M 0
    | succ i => simpa only [args,Fin.cons_succ] using Term.param (n := 1) ha
  exact hd.separate h hb

end Site

end Idempotent_Ultrafilters.Universe
