module

public import Idempotent_Ultrafilters.GenericShift

/-!
# From abstract reservoir filters to ultrafilter evaluations

A directed upward family of conditions yields a proper filter on subsets.
Every ultrafilter extending it is free. Meeting the deciding sets makes
the extension unique on the tested subsets and on every resolved name.
The global ultrafilter and global selectivity conclusions are conditional
on meeting *all* tests of the corresponding sort.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Forcing

open Set Filter

structure ReservoirFilter (F : Set Cond) : Prop where
  nonempty : F.Nonempty
  upward : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F
  directed : ∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, r ≤ p ∧ r ≤ q

def trace (F : Set Cond) (A : Set ℕ) : Prop :=
  ∃ p ∈ F, (p.val \ A).Finite

def Realizes (F : Set Cond) (u : Ultrafilter ℕ) : Prop :=
  Free u ∧ ∀ p ∈ F, p.val ∈ u

variable {F : Set Cond} {u : Ultrafilter ℕ} {A : Set ℕ}

theorem trace_infinite (h : trace F A) : A.Infinite := by
  obtain ⟨p, _, hp⟩ := h
  apply (p.infinite.sdiff hp).mono
  intro i hi
  exact by_contra fun e => hi.2 ⟨hi.1, e⟩

theorem trace_mono {B : Set ℕ} (h : trace F A) (e : A ⊆ B) : trace F B := by
  obtain ⟨p, hp, ht⟩ := h
  exact ⟨p, hp, ht.subset (sdiff_subset_sdiff_right e)⟩

theorem ReservoirFilter.inter (h : ReservoirFilter F) {B : Set ℕ}
    (ha : trace F A) (hb : trace F B) : trace F (A ∩ B) := by
  obtain ⟨p, hp, hpa⟩ := ha
  obtain ⟨q, hq, hqb⟩ := hb
  obtain ⟨r, hr, e, f⟩ := h.directed _ hp _ hq
  have he : r ≤ (⟨A, trace_infinite ⟨p, hp, hpa⟩⟩ : Cond) := e.trans hpa
  have hf : r ≤ (⟨B, trace_infinite ⟨q, hq, hqb⟩⟩ : Cond) := f.trans hqb
  refine ⟨r, hr, ?_⟩
  rw [sdiff_inter]
  exact (Cond.finite he).union (Cond.finite hf)

theorem ReservoirFilter.extension (h : ReservoirFilter F) :
    ∃ u : Ultrafilter ℕ, Realizes F u := by
  obtain ⟨p, hp⟩ := h.nonempty
  let g : Filter ℕ :=
    { sets := {A | trace F A}
      univ_sets := ⟨p, hp, by simp⟩
      sets_of_superset := fun ha e => trace_mono ha e
      inter_sets := fun ha hb => h.inter ha hb }
  have hn : ∅ ∉ g := fun e => trace_infinite e finite_empty
  let _ : NeBot g := ⟨fun e => hn (by rw [e]; trivial)⟩
  refine ⟨Ultrafilter.of g, ?_, fun q hq => Ultrafilter.of_le g (show q.val ∈ g from ?_)⟩
  · intro i hi
    have hc : {i}ᶜ ∈ g := by
      refine ⟨p, hp, (finite_singleton i).subset ?_⟩
      intro j hj
      exact not_not.mp hj.2
    exact Ultrafilter.compl_mem_iff_notMem.mp (Ultrafilter.of_le g hc) hi
  · exact ⟨q, hq, by simp⟩

theorem Realizes.mem (h : Realizes F u) (ha : trace F A) : A ∈ u := by
  have hi := trace_infinite ha
  obtain ⟨p, hp, e⟩ := ha
  exact upward (q := ⟨A, hi⟩) h.1 (h.2 p hp) e

theorem Realizes.decided (h : Realizes F u) (ha : ∃ p ∈ F, p ∈ setTest A) :
    A ∈ u ↔ trace F A := by
  refine ⟨?_, h.mem⟩
  intro he
  obtain ⟨p, hp, hs⟩ := ha
  have e := hs.resolve_right fun hc =>
    (Ultrafilter.compl_mem_iff_notMem.mp (mem_of_superset (h.2 p hp) hc)) he
  exact ⟨p, hp, by rw [sdiff_eq_empty.mpr e]; exact finite_empty⟩

theorem Realizes.read_name {I : Type} {τ : Name I} (h : Realizes F u)
    (hτ : ∃ p ∈ F, p ∈ resolved τ) (hf : ReservoirFilter F) :
    value τ u = {i | ∃ q ∈ F, q ∈ τ i} := by
  obtain ⟨p, hp, he⟩ := hτ
  ext i
  constructor
  · intro hm
    obtain ⟨q, hq, hle⟩ := (truth h.1 (h.2 p hp) (he i)).mp hm
    exact ⟨q, hf.upward hp hle, hq⟩
  · rintro ⟨q, hq, hm⟩
    exact ⟨q, hm, h.2 _ hq⟩

/-- No countability is assumed for this conditional statement. -/
theorem ReservoirFilter.selective (h : ReservoirFilter F)
    (hs : ∀ A, ∃ p ∈ F, p ∈ setTest A)
    (hc : ∀ c, ∃ p ∈ F, p ∈ colorTest c) :
    ∃ u : Ultrafilter ℕ, Selective.IsSelective u ∧ ∀ A, A ∈ u ↔ trace F A := by
  obtain ⟨u, hu⟩ := h.extension
  refine ⟨u, selective_if_all hu.1 ?_, fun A => hu.decided (hs A)⟩
  intro c
  obtain ⟨p, hp, e⟩ := hc c
  exact ⟨p, e, hu.2 p hp⟩

/-- The filter of conditions above a master meets each requirement of the
given catalogue. Its realizations exist and are selective on those tests. -/
theorem countable_filter {Γ : Set Request} (hc : Γ.Countable) (p : Cond) :
    ∃ F : Set Cond, ReservoirFilter F ∧ p ∈ F ∧
      (∀ R ∈ Γ, ∃ q ∈ F, q ∈ R.test) ∧
      (∃ u, Realizes F u) ∧
      (∀ u, Realizes F u → ∀ R ∈ Γ, R.holds u) := by
  obtain ⟨r, hr, h⟩ := master_exists hc p
  let F := {q | r ≤ q}
  have rr : r ∈ F := le_refl r
  have hf : ReservoirFilter F :=
    ⟨⟨r, rr⟩, fun e he => le_trans e he,
      fun _ e _ he => ⟨r, rr, e, he⟩⟩
  refine ⟨F, hf, hr, ?_, hf.extension, fun u hu => h.satisfies hu.1 (hu.2 r rr)⟩
  intro R hR
  obtain ⟨q, hq, e⟩ := h R hR
  exact ⟨q, e, hq⟩

end Idempotent_Ultrafilters.Forcing
