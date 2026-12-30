module

public import Idempotent_Ultrafilters.RegularLebesgueHulls
import all Idempotent_Ultrafilters.DyadicCode

/-! # Closed finite stages of an internally coded Fσ set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set Track
open scoped Classical

def hit (r : Set ℕ) (j : ℕ) (X : Set ℕ) := ∃ c, Bases.cell j c ∈ r ∧ agrees c X

def cutoff (M : Set V) (r : Set ℕ) (n : ℕ) : Mixed.Family :=
  {X ∈ reals M | ∃ j < n, ¬ hit r j X}

variable {M : Set V} {r X : Set ℕ} {n : ℕ}

theorem cutoff_mono (M : Set V) (r : Set ℕ) : Monotone (cutoff M r) := by
  rintro i j ij _ ⟨m,k,hk,d⟩
  exact ⟨m,k,hk.trans_le ij,d⟩

private theorem reflects (a : ∀ j < n, hit r j X) :
    ∃ m, ∀ Y, (∀ i < m, i ∈ Y ↔ i ∈ X) → ∀ j < n, hit r j Y := by
  have e (j : Fin n) : ∃ c, Bases.cell j.val c ∈ r ∧ agrees c X := a j.val j.isLt
  choose c mc hc using e
  let m := Finset.univ.sup fun j : Fin n => size (c j)
  refine ⟨m,fun Y h j hj => ⟨c ⟨j,hj⟩,mc ⟨j,hj⟩,?_⟩⟩
  intro i hi
  have le : size (c ⟨j,hj⟩) ≤ m :=
    Finset.le_sup (f := fun k : Fin n => size (c k)) (Finset.mem_univ _)
  exact (h i (hi.trans_le le)).trans (hc _ _ hi)

theorem missed (a : ∀ m, fits (cutoff M r n) m X) : ∃ j < n, ¬ hit r j X := by
  by_contra! ok
  obtain ⟨m,t⟩ := reflects ok
  obtain ⟨Y,⟨_,j,hj,d⟩,u⟩ := a m
  exact d (t Y u j hj)

theorem cutoff_closed (h : TransitiveZF M) (mr : r ∈ reals M) (n : ℕ) :
    Closed M (cutoff M r n) := by
  refine ⟨?_,fun _ m => m.1,fun _ m a => ⟨m,missed a⟩⟩
  refine (Rel.familyAbstraction h (fun _ : Env 0 => fun X => ∃ j < n, ¬ hit r j X) ?_).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  apply exNat h
  have j := (first M 1).num h
  apply ((j.mem (Term.param (nat_mem_model h n))).congr fun _ _ => nat_mem).and
  apply Definable.neg
  apply exNat h
  have c := (first M 2).num h
  exact (FilterTest.digit (numbered h j.lift c) (A := fun _ => r) (Term.param mr)).and
    (agrees_def h c ((first M 0).toReal h).weaken.weaken)

theorem miss_code (h : TransitiveZF M) (mr : r ∈ reals M) (j : ℕ) :
    ∃ d ∈ reals M, ∀ X, Sample.GCode d X ↔ ¬ hit r j X := by
  have a := Sample.gcode_of_local h
    (F := fun c _ X => ¬ (Bases.cell j c ∈ r ∧ agrees c X))
    (R := fun c _ m => size c = m)
    (fun c _ x => ((FilterTest.digit
      (numbered h (a := fun _ => j) (Term.param (nat_mem_model h j)) c)
      (A := fun _ => r) (Term.param mr)).and (agrees_def h c x)).neg)
    (fun c _ m => ((size_def h c).eq m).congr fun _ _ => nat_inj.eq_iff)
    (fun _ _ => ⟨_,rfl⟩) ?_
  · simpa [hit] using a
  rintro c _ _ rfl X Y e
  apply not_congr
  apply and_congr_right
  intro _
  exact ⟨fun d i hi => (e i hi).symm.trans (d i hi),fun d i hi => (e i hi).trans (d i hi)⟩

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
