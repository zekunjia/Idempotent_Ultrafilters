module

public import Idempotent_Ultrafilters.AlmostOrder
public import Idempotent_Ultrafilters.WordEndpoints
public import Idempotent_Ultrafilters.Ideal

/-!
# A passing ideal from a locally decided family

The quantification over an index class models the use of all evaluations,
not just one. Density lets any infinite reservoir occur at some index.
Local decision means that a positive statement at one index is witnessed
by a reservoir on which it holds at every index.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Filter Set

abbrev Indices := Set (Ultrafilter ℕ)
abbrev WordFamily := Ultrafilter ℕ → Ultrafilter Word

structure Rich (G : Indices) : Prop where
  free : ∀ u ∈ G, Free u
  dense : ∀ C : Set ℕ, C.Infinite → ∃ u ∈ G, C ∈ u

def Aligned (G : Indices) (p : WordFamily) : Prop :=
  ∀ u ∈ G, Ordered (p u) ∧ (p u).map lo = u ∧ (p u).map hi = u

def LocallyDecided (G : Indices) (p : WordFamily) : Prop :=
  ∀ u ∈ G, ∀ A ∈ p u, ∃ C ∈ u, ∀ w ∈ G, C ∈ w → A ∈ p w

def nullIdeal (G : Indices) (p : WordFamily) : Set Mask :=
  {A | ∀ u ∈ G, A ∉ p u}

variable {G : Indices} {p : WordFamily}

theorem rich_infinite {u : Ultrafilter ℕ} (hu : Free u) {C : Set ℕ} (hc : C ∈ u) :
    C.Infinite :=
  Forcing.infinite_mem hu hc

theorem positive_iff (A : Mask) : A ∉ nullIdeal G p ↔ ∃ u ∈ G, A ∈ p u := by
  simp [nullIdeal]

theorem Aligned.mx_mem (h : Aligned G p) {u : Ultrafilter ℕ} (hu : u ∈ G) (C : Set ℕ) :
    mx C ∈ p u ↔ C ∈ u := by
  change C ∈ (p u).map hi ↔ C ∈ u
  rw [(h u hu).2.2]

theorem Aligned.mn_mem (h : Aligned G p) {u : Ultrafilter ℕ} (hu : u ∈ G) (C : Set ℕ) :
    mn C ∈ p u ↔ C ∈ u := by
  change C ∈ (p u).map lo ↔ C ∈ u
  rw [(h u hu).2.1]

/-- The recurrence conclusion holds even after intersecting the section
with the original mask. -/
theorem Aligned.returns (h : Aligned G p) (A : Mask) (ha : A ∉ nullIdeal G p) :
    ∃ s ∈ A, A ∩ sec A s ∉ nullIdeal G p := by
  obtain ⟨u, hu, hp⟩ := (positive_iff A).mp ha
  obtain ⟨s, hs, ht⟩ := Ultrafilter.nonempty_of_mem
    (inter_mem hp (((h u hu).1.2 A).mp hp))
  exact ⟨s, hs, (positive_iff _).mpr ⟨u, hu, inter_mem hp ht⟩⟩

theorem passing_of_aligned (hg : Rich G) (h : Aligned G p) (hl : LocallyDecided G p) :
    Passing (nullIdeal G p) := by
  have sub {A B : Mask} (hs : A ⊆ B) (hb : B ∈ nullIdeal G p) : A ∈ nullIdeal G p :=
    fun u hu ha => hb u hu (mem_of_superset ha hs)
  refine ⟨fun _ _ => Ultrafilter.empty_notMem, fun e f => sub e f, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B ha hb u hu he
    exact (Ultrafilter.union_mem_iff.mp he).elim (ha u hu) (hb u hu)
  · intro C
    constructor
    · intro hn
      by_contra he
      obtain ⟨u, hu, hc⟩ := hg.dense C he
      exact hn u hu ((h.mx_mem hu C).mpr hc)
    · intro hf u hu hm
      exact rich_infinite (hg.free u hu) ((h.mx_mem hu C).mp hm) hf
  · intro C u hu
    rw [Ultrafilter.union_mem_iff, Ultrafilter.sdiff_mem_iff, Ultrafilter.sdiff_mem_iff,
      h.mx_mem hu, h.mn_mem hu]
    tauto
  · intro A ha
    obtain ⟨u, hu, hp⟩ := (positive_iff _).mp ha
    obtain ⟨C, hc, hf⟩ := hl u hu A hp
    refine ⟨C, rich_infinite (hg.free u hu) hc, ?_⟩
    intro w hw hn
    obtain ⟨he, hn'⟩ := (p w).sdiff_mem_iff.mp hn
    exact hn' (hf w hw ((h.mx_mem hw C).mp he))
  · intro A ha
    obtain ⟨s, hs, hret⟩ := h.returns A ha
    exact ⟨s, hs, fun he => hret (sub inter_subset_right he)⟩

end Idempotent_Ultrafilters.Words
