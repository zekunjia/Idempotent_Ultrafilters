module

public import Idempotent_Ultrafilters.PureSite
public import Idempotent_Ultrafilters.GalvinTerms
public import Idempotent_Ultrafilters.GalvinAbsolute
public import Idempotent_Ultrafilters.UniverseSelective

/-! # Accepting a family of finite patterns on an ultrafilter member -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Pure

open Set

variable {w F : Mixed.Family} {D : V} {s A : Set ℕ}

def Captured (M : Set V) (w F : Mixed.Family) (s : Set ℕ) :=
  ∃ A ∈ w, Galvin.Accept M F s A

def Next (M : Set V) (w F : Mixed.Family) (s : Set ℕ) :=
  {i : ℕ | Captured M w F (insert i s)}

theorem captured_def (h : TransitiveZF M) (hw : family w ∈ M)
    (hf : family F ∈ M) (hu : Mixed.FreeOn (reals M) w)
    {k : ℕ} {t : Env k → Set ℕ} (ht : RealTerm M t) :
    Definable M fun e => Captured M w F (t e) := by
  have d : Definable M fun e =>
      ∃ A ∈ reals M, A ∈ w ∧ Galvin.Accept M F (t e) A := by
    apply exReal h
    have b := (first M k).toReal h
    exact ((b.mem (Term.param hw)).congr fun _ _ => mem_family).and
      (Galvin.accept_def h hf ht.weaken b)
  exact d.congr fun _ _ => ⟨fun ⟨x,_,hx,e⟩ => ⟨x,hx,e⟩,
    fun ⟨x,hx,e⟩ => ⟨x,hu.subset hx,hx,e⟩⟩

theorem next_term (h : TransitiveZF M) (hw : family w ∈ M)
    (hf : family F ∈ M) (hu : Mixed.FreeOn (reals M) w)
    {k : ℕ} {t : Env k → Set ℕ} (ht : RealTerm M t) :
    RealTerm M fun e => Next M w F (t e) :=
  realAbstraction h (fun e i => Captured M w F (insert i (t e)))
    (captured_def h hw hf hu (Galvin.insert_term h ((first M k).num h) ht.weaken))

theorem large_infinite (h : TransitiveZF M) (hu : Mixed.FreeOn (reals M) w)
    (ha : A ∈ w) : A.Infinite := by
  refine infinite_of_forall_exists_gt fun i => ?_
  by_contra hn
  apply hu.empty
  rw [← show A ∩ Ioi i = ∅ from Set.eq_empty_iff_forall_notMem.mpr
    fun j hj => hn ⟨j,hj.1,hj.2⟩]
  exact hu.inter ha (tail h hu i)

theorem restore_first {X : Set ℕ} {i : ℕ} (hi : i ∈ X) (hm : ∀ j ∈ X, i ≤ j)
    (s : Set ℕ) (n : ℕ) :
    insert i s ∪ (X ∩ Ioi i ∩ Iio n) = s ∪ (X ∩ Iio (max (i+1) n)) := by
  ext j
  simp only [mem_union,mem_insert_iff,mem_inter_iff,mem_Ioi,mem_Iio]
  by_cases e : j = i
  · subst j; simp [hi]
  by_cases q : j ∈ X
  · have := hm j q
    simp only [e, q, false_or, true_and]
    exact or_congr Iff.rfl (by omega)
  · simp [e,q]

theorem finite_high (s : Set ℕ) (hs : s.Finite) : ∃ i, s ⊆ Iic i := hs.bddAbove

end Pure

end Idempotent_Ultrafilters.Universe
