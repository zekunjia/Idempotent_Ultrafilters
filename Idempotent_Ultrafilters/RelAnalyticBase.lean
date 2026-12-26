module

public import Idempotent_Ultrafilters.RelFront
public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.RawAlignment

/-!
# Internal finite tests for a projection of a closed relation

The numerical witness is coded by its graph. Two successive support
points give bounds on its initial coordinates, so that graph limits
cannot lose a value through escape to infinity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Analytic

open ForcingName Set

abbrev Predicate := Set ℕ → Set ℕ → (ℕ → ℕ) → Prop

/-- The graph form of the relation is uniformly definable. -/
def Internal (M : Set V) (P : Predicate) : Prop :=
  ∀ {k : ℕ} {a b g : Env k → Set ℕ}, RealTerm M a → RealTerm M b → RealTerm M g →
    Definable M (fun v => ∃ z : ℕ → ℕ, codeGraph z = g v ∧ P (a v) (b v) z)

/-- Closure in the finite-prefix topology restricted to internal triples. -/
def PrefixClosed (M : Set V) (P : Predicate) : Prop :=
  ∀ X ∈ reals M, ∀ Y ∈ reals M, ∀ z : ℕ → ℕ, MapCode M z →
    (∀ k : ℕ, ∃ B ∈ reals M, ∃ C ∈ reals M, ∃ w : ℕ → ℕ,
      MapCode M w ∧ P B C w ∧ ∀ i < k,
        (i ∈ B ↔ i ∈ X) ∧ (i ∈ C ↔ i ∈ Y) ∧ w i = z i) → P X Y z

def Bounded (t : Set ℕ) (z : ℕ → ℕ) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i < j → ∀ k ≤ i, z k ≤ j

def CodeBound (t g : Set ℕ) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i < j → ∀ k ≤ i, ∃ b : ℕ, b ≤ j ∧ Bases.cell k b ∈ g

def Pass (P : Predicate) (s t B Y g : Set ℕ) : Prop :=
  s ⊆ Bᶜ ∧ t ⊆ Y ∧ CodeBound t g ∧ ∃ z, codeGraph z = g ∧ P B Y z

def Compatible (M : Set V) (P : Predicate) (s t : Set ℕ) : Prop :=
  ∃ B ∈ reals M, ∃ Y ∈ reals M, ∃ g ∈ reals M, Pass P s t B Y g

variable {M : Set V} {P : Predicate} {p : Mixed.Family}

theorem code_iff (t : Set ℕ) (z : ℕ → ℕ) : CodeBound t (codeGraph z) ↔ Bounded t z := by
  constructor
  · intro h i hi j hj he k hk
    obtain ⟨b,hb,hb'⟩ := h i hi j hj he k hk
    exact (cell_mem.mp hb').le.trans hb
  · exact fun h i hi j hj he k hk => ⟨_,h i hi j hj he k hk,cell_mem.mpr rfl⟩

theorem code_def (h : TransitiveZF M) {k : ℕ} {t g : Env k → Set ℕ}
    (ht : RealTerm M t) (hg : RealTerm M g) : Definable M fun v => CodeBound (t v) (g v) := by
  unfold CodeBound
  apply allNat h
  have i := (first M k).num h
  apply (FilterTest.digit i ht.weaken).imp
  apply allNat h
  have j := (first M (k+1)).num h
  apply (FilterTest.digit j ht.weaken.weaken).imp
  apply ((i.lift.mem j).congr fun _ _ => nat_mem).imp
  apply allNat h
  have n := (first M (k+2)).num h
  apply (Diagonal.le n i.lift.lift).imp
  apply exNat h
  have b := (first M (k+3)).num h
  exact (Diagonal.le b j.lift.lift).and
    (FilterTest.digit (numbered h n.lift b) hg.weaken.weaken.weaken.weaken)

theorem pass_def (h : TransitiveZF M) (hd : Internal M P) {k : ℕ}
    {s t a b g : Env k → Set ℕ} (hs : RealTerm M s) (ht : RealTerm M t)
    (ha : RealTerm M a) (hb : RealTerm M b) (hg : RealTerm M g) :
    Definable M fun v => Pass P (s v) (t v) (a v) (b v) (g v) :=
  (subsetReal h hs (Cube.complement_term h ha)).and
    ((subsetReal h ht hb).and ((code_def h ht hg).and (hd ha hb hg)))

theorem code (h : TransitiveZF M) (hd : Internal M P) :
    ∃ c ∈ M, ∀ s ∈ reals M, ∀ t ∈ reals M,
      ZFSet.pair (real s) (real t) ∈ c ↔ ¬ Compatible M P s t := by
  apply Pure.stem_table h (P := fun s t => ¬ Compatible M P s t)
  intro k s t hs ht
  apply Definable.neg
  unfold Compatible
  apply exReal h
  apply exReal h
  apply exReal h
  exact pass_def h hd hs.weaken.weaken.weaken ht.weaken.weaken.weaken
    ((first M k).toReal h).weaken.weaken ((first M (k+1)).toReal h).weaken
    ((first M (k+2)).toReal h)

theorem thin (h : TransitiveZF M) (hp : SelectiveOn M p) {z : ℕ → ℕ} (hz : MapCode M z) :
    ∃ K ∈ p, Bounded K z := by
  apply Pure.diagonal_test h hp (R := fun i j => ∀ k ≤ i, z k ≤ j)
  · intro d i j hi hj
    apply allNat h
    have k := (first M d).num h
    exact (Diagonal.le k hi.lift).imp (Diagonal.le (apply_number h hz k) hj.lift)
  · intro i
    exact Pure.finite_intersection hp.1 (finite_Iic i) (fun k => Ici (z k))
      (fun k _ => hp.1.upward (Pure.tail h hp.1 (z k)) (tail_mem_reals h (z k))
        (fun _ hi => Nat.le_of_lt hi))

end Idempotent_Ultrafilters.Universe.Rel.Analytic
