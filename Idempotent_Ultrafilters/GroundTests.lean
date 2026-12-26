module

public import Idempotent_Ultrafilters.Selective
public import Idempotent_Ultrafilters.ReservoirNames

/-!
# Deciding sets, functions and pair colorings on reservoirs

Each fixed test is dense. A pair coloring can itself be a name: first
decide the whole coloring, then thin the deciding condition. A separate
dense requirement avoids any one previously specified ultrafilter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Forcing

open Set Filter

abbrev Coloring := ℕ → ℕ → Prop

def Homogeneous (c : Coloring) (A : Set ℕ) : Prop :=
  ∃ b : Prop, ∀ i ∈ A, ∀ j ∈ A, i < j → (c i j ↔ b)

def Simple (f : ℕ → ℕ) (A : Set ℕ) : Prop :=
  (∃ k, ∀ i ∈ A, f i = k) ∨ InjOn f A

def colorTest (c : Coloring) : Set Cond := {p | Homogeneous c p.val}
def functionTest (f : ℕ → ℕ) : Set Cond := {p | Simple f p.val}
def setTest (A : Set ℕ) : Set Cond := {p | p.val ⊆ A ∨ p.val ⊆ Aᶜ}
def avoidTest (u : Ultrafilter ℕ) : Set Cond := {p | p.val ∉ u}

theorem dense_set (A : Set ℕ) : Dense (setTest A) := by
  intro p
  by_cases h : (p.val ∩ A).Infinite
  · exact ⟨⟨_, h⟩, Or.inl inter_subset_right, Cond.of_subset inter_subset_left⟩
  have hfin : (p.val ∩ A).Finite := not_not.mp h
  have hi : (p.val \ A).Infinite := by
    apply (p.infinite.sdiff hfin).mono
    intro i e
    exact ⟨e.1, fun he => e.2 ⟨e.1, he⟩⟩
  exact ⟨⟨_, hi⟩, Or.inr (fun _ e => e.2), Cond.of_subset sdiff_subset⟩

theorem dense_avoid (u : Ultrafilter ℕ) : Dense (avoidTest u) := by
  intro p
  let f : ℕ → ℕ := fun i => (p.infinite.natEmbedding _ i).val
  have hf : Function.Injective f := fun _ _ h =>
    (p.infinite.natEmbedding _).injective (Subtype.ext h)
  let S (b : ℕ) := range (fun i => f (2*i+b))
  have hi (b : ℕ) : (S b).Infinite := by
    apply infinite_range_of_injective
    intro i j h
    have := hf h
    omega
  have hs (b) : S b ⊆ p.val := by
    rintro _ ⟨i, rfl⟩
    exact (p.infinite.natEmbedding _ (2*i+b)).property
  by_cases h : S 0 ∈ u
  · refine ⟨⟨_, hi 1⟩, ?_, Cond.of_subset (hs 1)⟩
    intro he
    obtain ⟨_, ⟨i, rfl⟩, j, hj⟩ := Ultrafilter.nonempty_of_mem (inter_mem h he)
    have := hf hj
    omega
  · exact ⟨⟨_, hi 0⟩, h, Cond.of_subset (hs 0)⟩

private theorem choose_color (c : Coloring) (u : Ultrafilter ℕ) :
    ∃ b : Prop, {i | {j | c i j ↔ b} ∈ u} ∈ u := by
  by_cases h : {i | {j | c i j} ∈ u} ∈ u
  · exact ⟨True, by simpa using h⟩
  refine ⟨False, mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr h) ?_⟩
  intro i hi
  change {j | c i j ↔ False} ∈ u
  simp only [iff_false]
  exact Ultrafilter.compl_mem_iff_notMem.mpr hi

/-- Pick a sequence from nested large sets, restricting all later choices
to the same color in the row selected at the current step. -/
theorem dense_color (c : Coloring) : Dense (colorTest c) := by
  intro p
  obtain ⟨u, hu, hp⟩ := free_below p
  obtain ⟨b, hb⟩ := choose_color c u
  let B := p.val ∩ {i | {j | c i j ↔ b} ∈ u}
  let State := {S : Set ℕ // S ∈ u ∧ S ⊆ B}
  have next (s : State) :
      ∃ i ∈ s.val, ∃ t : State, t.val ⊆ s.val ∧ ∀ j ∈ t.val, i < j ∧ (c i j ↔ b) := by
    obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem s.property.1
    have hr : {j | c i j ↔ b} ∈ u := (s.property.2 hi).2
    let T := s.val ∩ ({j | i+1 ≤ j} ∩ {j | c i j ↔ b})
    refine ⟨i, hi, ⟨T, inter_mem s.property.1 (inter_mem (hu.tail _) hr),
      inter_subset_left.trans s.property.2⟩, inter_subset_left, fun _ h => h.2⟩
  choose a ha step hs he using next
  let run := Nat.rec (motive := fun _ => State) ⟨B, inter_mem hp hb, Subset.rfl⟩
    fun _ s => step s
  let f (n : ℕ) := a (run n)
  have hm : Antitone fun n => (run n).val := antitone_nat_of_succ_le fun n => hs (run n)
  have H (n m : ℕ) (hnm : n < m) : f n < f m ∧ (c (f n) (f m) ↔ b) :=
    he (run n) (f m) (hm (show n+1 ≤ m from hnm) (ha (run m)))
  have hf : StrictMono f := fun n m h => (H n m h).1
  refine ⟨⟨range f, infinite_range_of_injective hf.injective⟩, ⟨b, ?_⟩, Cond.of_subset ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact (H i j (hf.lt_iff_lt.mp h)).2
  · rintro _ ⟨i, rfl⟩
    exact ((run i).property.2 (ha (run i))).1

theorem simple_of_homogeneous (f : ℕ → ℕ) (p : Cond)
    (h : Homogeneous (fun i j => f i = f j) p.val) : Simple f p.val := by
  obtain ⟨b, hb⟩ := h
  by_cases he : b
  · obtain ⟨i, hi⟩ := p.infinite.nonempty
    refine Or.inl ⟨f i, ?_⟩
    intro j hj
    rcases lt_trichotomy i j with hl | rfl | hg
    · exact ((hb i hi j hj hl).mpr he).symm
    · rfl
    · exact (hb j hj i hi hg).mpr he
  · refine Or.inr ?_
    intro i hi j hj e
    rcases lt_trichotomy i j with hl | rfl | hg
    · exact (he ((hb i hi j hj hl).mp e)).elim
    · rfl
    · exact (he ((hb j hj i hi hg).mp e.symm)).elim

theorem dense_function (f : ℕ → ℕ) : Dense (functionTest f) := by
  intro p
  obtain ⟨q, hq, he⟩ := dense_color (fun i j => f i = f j) p
  exact ⟨q, simple_of_homogeneous f q hq, he⟩

/-- Turn a name for a binary relation into a coloring by any ground rule.
This includes the rule testing whether two rows of a graph are identical. -/
abbrev PairName := Name (ℕ × ℕ)

def namedTest (τ : PairName) (rule : Set (ℕ × ℕ) → Coloring) : Set Cond :=
  {p | ∃ E : Set (ℕ × ℕ), Homogeneous (rule E) p.val ∧
    ∀ u : Ultrafilter ℕ, Free u → p.val ∈ u → value τ u = E}

theorem dense_named (τ : PairName) (rule : Set (ℕ × ℕ) → Coloring) :
    Dense (namedTest τ rule) := by
  intro p
  obtain ⟨q, hq, E, hs⟩ := decide_name τ p
  obtain ⟨r, hr, he⟩ := dense_color (rule E) q
  exact ⟨r, ⟨E, hr, fun u hu hm => hs _ hu (upward hu hm he)⟩, he.trans hq⟩

def pairs (E : Set (ℕ × ℕ)) : Coloring := fun i j => (i,j) ∈ E
def sameRows (E : Set (ℕ × ℕ)) : Coloring := fun i j => ∀ k, (i,k) ∈ E ↔ (j,k) ∈ E

theorem selective_for_name {u : Ultrafilter ℕ} {τ : PairName} (hf : Free u)
    (hh : Meets u (namedTest τ sameRows))
    {f : ℕ → ℕ} (h : ∀ i j, (i,j) ∈ value τ u ↔ f i = j) :
    ∃ A ∈ u, Simple f A := by
  obtain ⟨p, ⟨E, hb, he⟩, hp⟩ := hh
  rw [← he u hf hp] at hb
  have eq : sameRows (value τ u) = fun i j => f i = f j := by
    funext i j
    apply propext
    constructor
    · intro hs
      exact ((h j (f i)).mp ((hs (f i)).mp ((h i _).mpr rfl))).symm
    · intro e k
      rw [h, h, e]
  rw [eq] at hb
  exact ⟨p.val, hp, simple_of_homogeneous _ p hb⟩

theorem selective_if_all {u : Ultrafilter ℕ} (hf : Free u)
    (hc : ∀ c, Meets u (colorTest c)) : Selective.IsSelective u := by
  refine ⟨hf, ?_⟩
  intro c
  obtain ⟨p, hp, hm⟩ := hc c
  exact ⟨p.val, hm, hp⟩

end Idempotent_Ultrafilters.Forcing
