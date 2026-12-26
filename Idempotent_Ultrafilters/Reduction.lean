module

public import Idempotent_Ultrafilters.Basic

@[expose] public section

open Filter

namespace Idempotent_Ultrafilters

/-- Encode the ordered product on naturals, with the first coordinate outermost. -/
noncomputable def tensor (V W : Ultrafilter ℕ) : Ultrafilter ℕ :=
  V.bind fun i => W.map (Nat.pair i)

theorem tensor_free {V W : Ultrafilter ℕ} (_hV : Free V) (hW : Free W) :
    Free (tensor V W) := by
  intro n hn
  change {i | {j | Nat.pair i j = n} ∈ W} ∈ V at hn
  obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hn
  apply hW n.unpair.2
  apply Filter.mem_of_superset (show {j | Nat.pair i j = n} ∈ W from hi)
  intro j hj
  change Nat.pair i j = n at hj
  simp [← hj]

theorem tensor_mem (V W : Ultrafilter ℕ) (R : Set (ℕ × ℕ)) :
    Product V W R ↔ Nat.unpair ⁻¹' R ∈ tensor V W := by
  change _ ↔ {i | {j | Nat.unpair (Nat.pair i j) ∈ R} ∈ W} ∈ V
  simp only [Nat.unpair_pair, Product]

def AvoidsProducts (U : Ultrafilter ℕ) : Prop :=
  ∀ V W : Ultrafilter ℕ, Free V → Free W → ∀ r, ¬ Red U r (fun x => x ∈ tensor V W)

def AvoidsIdempotents (U : Ultrafilter ℕ) : Prop :=
  ∀ q : Ultrafilter ℕ, Free q → Idempotent q → ∀ r, ¬ Red U r (fun x => x ∈ q)

theorem Strict.reads {F : Set ℕ → Set ℕ} (h : Strict F) : Reads F :=
  fun n => ⟨n, h n⟩

theorem Reads.preimage (f : ℕ → ℕ) : Reads (fun x => f ⁻¹' x) :=
  fun n => ⟨f n + 1, fun _ _ h => h _ (Nat.lt_succ_self _)⟩

theorem Reads.bound {F : Set ℕ → Set ℕ} (hf : Reads F) (k : ℕ) :
    ∃ l, ∀ x y : Set ℕ, (∀ i : ℕ, i < l → (i ∈ x ↔ i ∈ y)) →
      ∀ j, j < k → (j ∈ F x ↔ j ∈ F y) := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := hf k
    refine ⟨max l m, fun x y h j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h'
    · exact hm x y fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))
    · exact hl x y (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))) j h'

theorem Reads.comp {F G : Set ℕ → Set ℕ} (hf : Reads F) (hg : Reads G) : Reads (F ∘ G) := by
  intro n
  obtain ⟨k,hk⟩ := hf n
  obtain ⟨l,hl⟩ := hg.bound k
  exact ⟨l, fun x y h => hk _ _ (hl x y h)⟩

variable {U : Ultrafilter ℕ} {r : ℕ} {D : Set ℕ → Prop}

theorem Red.precomp (h : Red U r D) {F : Set ℕ → Set ℕ} (hf : Reads F) :
    Red U r (fun x => D (F x)) := by
  induction h with
  | query G hg => exact .query _ (hg.comp hf)
  | sup D _ ih => exact .sup (fun i x => D i (F x)) ih
  | inf D _ ih => exact .inf (fun i x => D i (F x)) ih

theorem Red.neg (h : Red U r D) : Red U r (fun x => ¬ D x) := by
  induction h with
  | query F hf =>
    have hc : Reads (fun x => (F x)ᶜ) := by
      intro n
      obtain ⟨k,hk⟩ := hf n
      exact ⟨k, fun x y h => not_congr (hk x y h)⟩
    simpa only [Ultrafilter.compl_mem_iff_notMem] using Red.query (U := U) _ hc
  | sup D _ ih =>
    simpa only [not_exists] using Red.inf (U := U) (fun i x => ¬ D i x) ih
  | inf D _ ih =>
    simpa only [not_forall] using Red.sup (U := U) (fun i x => ¬ D i x) ih

end Idempotent_Ultrafilters
