module

public import Idempotent_Ultrafilters.RamseyContact

/-!
# Recovery by a finite-to-one surjection

A further sparse subsequence separates the pairs of an interval label and
its chosen representative. Swapping these pairs produces an involution.
Composing it with the interval quotient fixes all retained representatives
and recovers the original ultrafilter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set Filter

variable {Y X W : Set ℕ} {R : Relation} {f k : ℕ → ℕ} {G : Indices} {q : Evaluation}

private theorem sparse_pairs (hf : StrictMono f) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ i ∈ S, f i ∈ S → f i = i := by
  let z := Nat.rec (motive := fun _ => ℕ) 0 fun _ a => f a + 1
  have hz : StrictMono z := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_succ_of_le (hf.id_le (z i))
  refine ⟨range z, infinite_range_of_injective hz.injective, ?_⟩
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  rcases lt_trichotomy i j with h | rfl | h
  · have he : f (z i) < z j := hz.monotone (show i+1 ≤ j from h)
    exact (he.ne hj.symm).elim
  · exact hj.symm
  · exact ((hz h).not_ge ((hf.id_le _).trans hj.ge)).elim

private theorem Partition.relabel (h : Partition Y R f k) :
    ∃ r ⊆ range f, r.Infinite ∧ ∃ π : Equiv.Perm ℕ, ∀ n ∈ r, π (k n) = n := by
  classical
  obtain ⟨S, hs, hfix⟩ := sparse_pairs h.inc
  let T := f '' S
  let swap (n : ℕ) := if n ∈ S then f n else if n ∈ T then k n else n
  have e₁ (i : ℕ) (hi : i ∈ S) : swap i = f i := ite_eq_left hi
  have e₂ (i : ℕ) (hi : i ∈ S) : swap (f i) = i := by
    by_cases he : f i ∈ S
    · rw [hfix i hi he, e₁ i hi, hfix i hi he]
    · have ht : f i ∈ T := mem_image_of_mem f hi
      simp only [swap, ite_eq_right he, ite_eq_left ht, h.retract]
  have inv : Function.Involutive swap := by
    intro n
    by_cases he : n ∈ S
    · rw [e₁ n he, e₂ n he]
    by_cases ht : n ∈ T
    · obtain ⟨i, hi, rfl⟩ := ht
      rw [e₂ i hi, e₁ i hi]
    · have eq : swap n = n := by simp [swap, he, ht]
      rw [eq, eq]
  refine ⟨T, image_subset_range _ _, hs.image h.inc.injective.injOn, inv.toPerm, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  rw [h.retract]
  exact e₁ i hi

/-- The interval map is monotone and onto, and every fiber is finite.
The relabeled map is again onto and finite-to-one, and fixes the reservoir. -/
def Recovers (G : Indices) (q : Evaluation) (r : Set ℕ) (k : ℕ → ℕ) (π : Equiv.Perm ℕ) : Prop :=
  Monotone k ∧ Function.Surjective k ∧ (∀ i, {j | k j = i}.Finite) ∧
    Function.Surjective (π ∘ k) ∧ (∀ i, {j | (π ∘ k) j = i}.Finite) ∧
    (∀ n ∈ r, (π ∘ k) n = n) ∧
    ∀ u ∈ G, r ∈ u → (q u).map k = u.map k ∧ (q u).map (π ∘ k) = u

theorem Contact.relabel (h : Contact G q Y R) (hg : Rich G)
    (hy : Y.Infinite) (hr : FiniteNeighbors R) :
    ∃ r ⊆ Y, r.Infinite ∧ ∃ k π, Recovers G q r k π := by
  obtain ⟨f, k, hp⟩ := hr.partition hy
  obtain ⟨r, hs, hi, π, hπ⟩ := hp.relabel
  have hk : Function.Surjective k := fun i => ⟨f i, hp.retract i⟩
  refine ⟨r, hs.trans (range_subset_iff.mpr hp.inside), hi, k, π, hp.mono, hk,
    hp.finite, π.surjective.comp hk, ?_, hπ, ?_⟩
  · intro i
    exact (hp.finite (π.symm i)).subset fun j hj =>
      π.injective ((show π (k j) = i from hj).trans (π.apply_symm_apply i).symm)
  · intro u hu he
    have eq := h.images hg hp u hu (mem_of_superset he hs)
    refine ⟨eq, ?_⟩
    rw [← Ultrafilter.map_map, eq, Ultrafilter.map_map]
    apply Ultrafilter.ext
    intro A
    change (∀ᶠ n in u, π (k n) ∈ A) ↔ ∀ᶠ n in u, n ∈ A
    exact eventually_congr ((show ∀ᶠ n in u, n ∈ r from he).mono fun n hn => by rw [hπ n hn])

/-- The conditions admitting such a recovery map are dense below X. -/
theorem LocalFree.recover (h : LocalFree G q X) (hg : Rich G)
    (hr : Uniformizes G q X) (hw : W ⊆ X) (hi : W.Infinite) :
    ∃ r ⊆ W, r.Infinite ∧ ∃ k π, Recovers G q r k π := by
  obtain ⟨Y, hy, hyi, R, hf, hc⟩ := h.contact hg hr hw hi
  obtain ⟨r, hs, hr⟩ := hc.relabel hg hyi hf
  exact ⟨r, hs.trans hy, hr⟩

end Idempotent_Ultrafilters.Words
