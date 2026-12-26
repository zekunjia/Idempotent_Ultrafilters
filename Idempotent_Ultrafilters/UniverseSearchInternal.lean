module

public import Idempotent_Ultrafilters.UniverseSearchTree
public import Idempotent_Ultrafilters.RelTrackReflect

/-! # Internal branches for numerical search trees -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName

variable {M : Set V} {Q : ℕ → (ℕ → ℕ) → Prop}

/-- It suffices to define the test on numerical nodes. Reflection applies
to the assertion that the initial segment is represented by a passing
node, so no uniform code for testing infinite sequences is required. -/
theorem search_internal (h : TransitiveZF M) (hc : InternalChoice M)
    (d : ∀ {k} {i : Env k → ℕ}, Number M i →
      Definable M (fun v => Q (size (i v)) (entry (i v))))
    (loc : ∀ n s t, (∀ i < n, s i = t i) → (Q n s ↔ Q n t))
    (down : ∀ n m s, n ≤ m → Q m s → Q n s) :
    (¬ WellFounded (fun i j => extendsByOne i j ∧ Q (size i) (entry i))) ↔
      ∃ s, MapCode M s ∧ ∀ n, Q n s := by
  rw [search_iff loc down]
  refine ⟨?_,fun ⟨s,_,e⟩ => ⟨s,e⟩⟩
  rintro ⟨s,hs⟩
  let D (n : ℕ) (w : ℕ → ℕ) :=
    ∃ i, size i = n ∧ Q (size i) (entry i) ∧ ∀ a < n, entry i a = w a
  have dd : ∀ {k : ℕ} {n : Env k → ℕ} {g : Env k → Set ℕ}, Number M n → RealTerm M g →
      Definable M fun v => D (n v) (Recovery.decode (g v)) := by
    intro k n g hn hg
    unfold D
    apply exNat h
    have i := (first M k).num h
    apply (((size_def h i).eq hn.lift).congr fun _ _ => nat_inj.eq_iff).and
    apply (d i).and
    apply allNat h
    have a := (first M (k+1)).num h
    exact ((a.mem hn.lift.lift).congr fun _ _ => nat_mem).imp
      (((entry_def h i.lift a).eq (Recovery.decode_term h hg.weaken.weaken a)).congr
        fun _ _ => nat_inj.eq_iff)
  have approx (n : ℕ) : ∃ w, MapCode M w ∧ (∀ a < n, w a = s a) ∧ D n w := by
    obtain ⟨i,len,eq⟩ := node_exists s n
    have he : Unary M (entry i) :=
      fun a => entry_def h (f := fun _ => i) (Term.param (nat_mem_model h i)) a
    refine ⟨_,he.graph_mem h,eq,i,len,?_,fun _ _ => rfl⟩
    rw [len]
    exact (loc n _ s eq).mpr (hs n)
  obtain ⟨w,mw,success⟩ := Rel.Profile.reflect_track_exact h hc dd approx
  refine ⟨w,mw,fun n => ?_⟩
  obtain ⟨u,_,eq,i,len,q,e⟩ := success n
  rw [len] at q
  exact (loc n _ w fun a ha => (e a ha).trans (eq a ha)).mp q

end Idempotent_Ultrafilters.Universe.Track
