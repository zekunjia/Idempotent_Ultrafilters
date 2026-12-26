module

public import Idempotent_Ultrafilters.UniverseSequence
public import Idempotent_Ultrafilters.UniverseBase
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Thinning an internal infinite set for an internal function

An infinite fiber gives the constant case. Otherwise the first point
of each nonempty fiber is a definable selector on the given set, and the
union of finitely many fibers could not exhaust that set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {k : ℕ} {a b : Env k → ℕ}

theorem apply_number (h : TransitiveZF M) {f : ℕ → ℕ}
    (hf : omegaGraph (fun i => nat (f i)) ∈ M) (ha : Number M a) :
    Number M fun v => f (a v) := by
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  apply ((ha.lift.pair (first M k) h).mem (Term.param hf)).congr
  intro v _
  rw [pair_mem_omegaGraph]
  exact eq_comm

theorem eqNat (ha : Number M a) (hb : Number M b) :
    Definable M fun v => a v = b v := (ha.eq hb).congr fun _ _ => nat_inj.eq_iff

theorem thin_def (h : TransitiveZF M) {f : ℕ → ℕ}
    (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    {k : ℕ} {b : Env k → Set ℕ} (hb : RealTerm M b) :
    Definable M fun v => (∃ c, ∀ n ∈ b v, f n = c) ∨ Set.InjOn f (b v) := by
  have hc : Definable M fun v => ∃ c, ∀ n ∈ b v, f n = c := by
    apply exNat h
    apply allNat h
    have c := ((first M k).num h).lift
    have n := (first M (k+1)).num h
    exact (FilterTest.digit n hb.weaken.weaken).imp (eqNat (apply_number h hf n) c)
  have he : Definable M fun v => ∀ i ∈ b v, ∀ j ∈ b v, f i = f j → i = j := by
    apply allNat h
    have i := (first M k).num h
    apply (FilterTest.digit i hb.weaken).imp
    apply allNat h
    have j := (first M (k+1)).num h
    apply (FilterTest.digit j hb.weaken.weaken).imp
    exact (eqNat (apply_number h hf i.lift) (apply_number h hf j)).imp (eqNat i.lift j)
  exact hc.or (he.congr fun _ _ =>
    ⟨fun e i hi j hj => e i hi j hj,fun e _ hi _ hj => e hi hj⟩)

theorem thin_function (h : TransitiveZF M) {f : ℕ → ℕ}
    (hf : omegaGraph (fun i => nat (f i)) ∈ M)
    {A : Set ℕ} (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B.Infinite ∧ B ⊆ A ∧
      ((∃ c, ∀ n ∈ B, f n = c) ∨ Set.InjOn f B) := by
  classical
  have a : RealTerm M (fun _ : Env 1 => A) := Term.param ha
  have n := (first M 0).num h
  have fn := apply_number h hf n
  let fiber (c : ℕ) := {i ∈ A | f i = c}
  by_cases e : ∃ c, (fiber c).Infinite
  · obtain ⟨c,he⟩ := e
    have hc : Number M (fun _ : Env 1 => c) := Term.param (nat_mem_model h c)
    have d : RealTerm M (fun _ : Env 0 => fiber c) :=
      realAbstraction h (fun _ i => i ∈ A ∧ f i = c)
        ((FilterTest.digit n a).and (eqNat fn hc))
    exact ⟨_,d.closed Fin.elim0 (fun i => Fin.elim0 i),he,fun _ t => t.1,
      Or.inl ⟨c,fun _ t => t.2⟩⟩
  let B := {i ∈ A | ∀ j ∈ A, f i = f j → i ≤ j}
  have d : RealTerm M (fun _ : Env 0 => B) := by
    apply realAbstraction h (fun _ i => i ∈ A ∧ ∀ j ∈ A, f i = f j → i ≤ j)
    apply (FilterTest.digit n a).and
    apply allNat h
    have m := (first M 1).num h
    apply (FilterTest.digit m a.weaken).imp
    apply (eqNat fn.lift (apply_number h hf m)).imp
    exact (m.mem n.lift).neg.congr fun _ _ => by simp
  refine ⟨B,d.closed Fin.elim0 (fun i => Fin.elim0 i),?_,fun _ t => t.1,
    Or.inr (fun _ u _ v eq => le_antisymm (u.2 _ v.1 eq) (v.2 _ u.1 eq.symm))⟩
  intro hfin
  have hs (i) : (fiber i).Finite := not_infinite.mp (fun he => e ⟨i,he⟩)
  apply hi
  apply (hfin.biUnion (fun i _ => hs (f i))).subset
  intro i hi'
  have ex : ∃ j, j ∈ A ∧ f j = f i := ⟨i,hi',rfl⟩
  obtain ⟨hj,eq⟩ := Nat.find_spec ex
  have firstOcc : Nat.find ex ∈ B :=
    ⟨hj,fun j h' he => Nat.find_min' ex ⟨h',he.symm.trans eq⟩⟩
  exact mem_biUnion firstOcc ⟨hi',eq.symm⟩

end Idempotent_Ultrafilters.Universe
