module

public import Idempotent_Ultrafilters.RegularLebesgueCutoff
import all Idempotent_Ultrafilters.LawRegularIntersection

/-! # Exhausting a coded Fσ set on the whole Cantor space

If an ambient sequence misses a specified open test, then in each
cylinder about it some internal sequence misses that same test.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue

open ForcingName Set

variable {M : Set V} {r : Set ℕ}

theorem stages (M : Set V) (r : Set ℕ) : Monotone (fun n => body (cutoff M r n)) := by
  intro i j ij x hx
  rw [body_iff] at hx ⊢
  exact fun k => (hx k).imp fun _ u => ⟨cutoff_mono M r ij u.1,u.2⟩

private theorem extend (h : TransitiveZF M) (dc : DependentChoice M)
    (mr : r ∈ reals M) {x : ℕ → Bool} {j : ℕ} (d : ¬ hit r j (bits x)) :
    x ∈ body (cutoff M r (j+1)) := by
  obtain ⟨p,mp,e⟩ := miss_code h mr j
  rw [body_iff]
  intro n
  have u := cylinder_closed h x n
  have a : Sample.Certificate.Body {A ∈ reals M | Matches (front n x) A} (bits x) := by
    intro k
    let Y := bits x ∩ Iio (max n k)
    have m : Y ∈ reals M := Two.finite_real h ((finite_Iio _).inter_of_right _)
    exact ⟨Y,⟨m,fun i => and_iff_left (i.isLt.trans_le (le_max_left ..))⟩,
      fun _ hi => and_iff_left (hi.trans_le (le_max_right ..))⟩
  obtain ⟨Y,m,a',t⟩ := Sample.Certificate.reflect h dc mp u.1 ((e _).mpr d) a
  exact ⟨Y,⟨m,j,Nat.lt_succ_self j,(e _).mp a'⟩,fun i hi => (u.2.2 Y m t).2 ⟨i,hi⟩⟩

theorem exhaust (h : TransitiveZF M) (dc : DependentChoice M) (mr : r ∈ reals M)
    (x : ℕ → Bool) : x ∈ ⋃ n, body (cutoff M r n) ↔ ¬ Sample.GCode r (bits x) := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,a⟩ g
    obtain ⟨j,_,d⟩ := missed ((body_iff _ _).mp a)
    exact d (g j)
  · intro d
    obtain ⟨j,w⟩ := not_forall.mp d
    exact ⟨j+1,extend h dc mr w⟩

end Idempotent_Ultrafilters.Universe.Dyadic.Lebesgue
