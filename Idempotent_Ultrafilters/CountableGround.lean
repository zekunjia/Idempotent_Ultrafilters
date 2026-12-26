module

public import Idempotent_Ultrafilters.GroundTests

/-!
# Simultaneous decisions on a countable ground catalogue

The catalogue is an actual countable set of requirements in the ambient
universe. Each real or graph name can be assigned a ground value before
the free ultrafilter is chosen. All evaluations on the resulting cone agree
with this assignment. Selectivity is asserted on the specified tests,
not on every function of the ambient universe.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Forcing

open Set Filter

inductive Request where
  | subset (A : Set ℕ)
  | function (f : ℕ → ℕ)
  | coloring (c : Coloring)
  | real (τ : Name ℕ)
  | relation (τ : PairName)
  | graph (τ : PairName)
  | avoid (u : Ultrafilter ℕ)
  | dense (D : Set Cond) (h : Dense D)

def Request.test : Request → Set Cond
  | .subset A => setTest A
  | .function f => functionTest f
  | .coloring c => colorTest c
  | .real τ => resolved τ
  | .relation τ => resolved τ ∩ namedTest τ pairs
  | .graph τ => resolved τ ∩ namedTest τ sameRows
  | .avoid u => avoidTest u
  | .dense D _ => D

private theorem named_and_resolved (τ : PairName) (rule : Set (ℕ × ℕ) → Coloring) :
    Dense (resolved τ ∩ namedTest τ rule) := by
  intro p
  obtain ⟨q, hq, h⟩ := dense_resolved τ p
  obtain ⟨r, hr, e⟩ := dense_color (rule (read τ q)) q
  exact ⟨r, ⟨fun i => decision_strengthen (hq i) e, read τ q, hr,
    fun _ hu hm => value_eq_read hu (upward hu hm e) hq⟩, e.trans h⟩

theorem Request.dense_test (R : Request) : Dense R.test := by
  cases R with
  | subset _ => exact dense_set _
  | function _ => exact dense_function _
  | coloring _ => exact dense_color _
  | real _ => exact dense_resolved _
  | relation _ | graph _ => exact named_and_resolved _ _
  | avoid _ => exact dense_avoid _
  | dense _ h => exact h

def Request.holds (u : Ultrafilter ℕ) : Request → Prop
  | .subset A => ∃ B ∈ u, B ⊆ A ∨ B ⊆ Aᶜ
  | .function f => ∃ B ∈ u, Simple f B
  | .coloring c => ∃ B ∈ u, Homogeneous c B
  | .real τ => ∃ p : Cond, p.val ∈ u ∧ p ∈ resolved τ ∧ value τ u = read τ p
  | .relation τ => ∃ B ∈ u, Homogeneous (pairs (value τ u)) B
  | .graph τ => ∀ f : ℕ → ℕ, (∀ i j, (i,j) ∈ value τ u ↔ f i = j) →
        ∃ B ∈ u, Simple f B
  | .avoid v => u ≠ v
  | .dense D _ => Meets u D

theorem Request.sound {R : Request} {u : Ultrafilter ℕ} (hf : Free u)
    (h : Meets u R.test) : R.holds u := by
  obtain ⟨p, hp, hm⟩ := h
  cases R with
  | subset _ | function _ | coloring _ => exact ⟨p.val, hm, hp⟩
  | real τ => exact ⟨p, hm, hp, value_eq_read hf hm hp⟩
  | relation τ =>
    obtain ⟨E, he, hE⟩ := hp.2
    rw [← hE u hf hm] at he
    exact ⟨p.val, hm, he⟩
  | graph τ => exact fun _ h => selective_for_name hf ⟨p, hp.2, hm⟩ h
  | avoid v => exact fun he => (show p.val ∉ v from hp) (he ▸ hm)
  | dense _ _ => exact ⟨p, hp, hm⟩

/-- A condition below a witness of every required test. -/
def Master (Γ : Set Request) (r : Cond) : Prop := ∀ R ∈ Γ, Above r R.test

variable {Γ : Set Request} {r : Cond} {u : Ultrafilter ℕ}

theorem master_exists (hc : Γ.Countable) (p : Cond) : ∃ r ≤ p, Master Γ r := by
  let _ : Countable Γ := hc
  obtain ⟨r, hr, he⟩ := dense_countable (fun R : Γ => R.val.test)
    (fun R => R.val.dense_test) p
  exact ⟨r, hr, fun R h => he ⟨R, h⟩⟩

theorem Master.generic (h : Master Γ r) (hf : Free u) (hm : r.val ∈ u) :
    Generic (Request.test '' Γ) u := by
  refine ⟨hf, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨p, hp, e⟩ := h R hR
  exact ⟨p, hp, upward hf hm e⟩

theorem Master.satisfies (h : Master Γ r) (hf : Free u) (hm : r.val ∈ u) :
    ∀ R ∈ Γ, R.holds u :=
  fun _ hR => Request.sound hf ((h.generic hf hm).2 _ (mem_image_of_mem _ hR))

theorem Master.real_value (h : Master Γ r) {τ : Name ℕ} (hτ : Request.real τ ∈ Γ)
    (hf : Free u) (hm : r.val ∈ u) : value τ u = read τ r := by
  obtain ⟨p, hp, e⟩ := h _ hτ
  exact value_eq_read hf hm fun i => decision_strengthen (hp i) e

theorem Master.pair_value (h : Master Γ r) {τ : PairName}
    (hτ : Request.relation τ ∈ Γ ∨ Request.graph τ ∈ Γ)
    (hf : Free u) (hm : r.val ∈ u) : value τ u = read τ r := by
  apply value_eq_read hf hm
  rcases hτ with he | he <;> obtain ⟨p, hp, e⟩ := h _ he <;>
    exact fun i => decision_strengthen (hp.1 i) e

/-- The cone fixes membership in every named ground subset as well. -/
theorem Master.subset_value (h : Master Γ r) {A : Set ℕ} (hA : Request.subset A ∈ Γ)
    (hf : Free u) (hm : r.val ∈ u) : A ∈ u ↔ (r.val \ A).Finite := by
  constructor
  · intro ha
    obtain ⟨p, hp, e⟩ := h _ hA
    rcases hp with hs | hs
    · exact (Cond.finite e).subset (sdiff_subset_sdiff_right hs)
    · exact (Ultrafilter.compl_mem_iff_notMem.mp
        (mem_of_superset (upward hf hm e) hs) ha).elim
  · intro he
    by_contra hn
    exact infinite_mem hf (inter_mem hm (Ultrafilter.compl_mem_iff_notMem.mpr hn)) he

theorem generic_for_catalogue (hc : Γ.Countable) (p : Cond) :
    ∃ u : Ultrafilter ℕ, p.val ∈ u ∧ Generic (Request.test '' Γ) u ∧ ∀ R ∈ Γ, R.holds u := by
  obtain ⟨r, hr, h⟩ := master_exists hc p
  obtain ⟨u, hf, hm⟩ := free_below r
  exact ⟨u, upward hf hm hr, h.generic hf hm, h.satisfies hf hm⟩

/-- Uniform localization in explicit countable ground sets of real values
and graph values. These two sets and the condition are chosen first. -/
theorem countable_values (hc : Γ.Countable) (p : Cond) :
    ∃ r ≤ p, ∃ (S : Set (Set ℕ)) (T : Set (Set (ℕ × ℕ))), S.Countable ∧ T.Countable ∧
      ∀ u : Ultrafilter ℕ, Free u → r.val ∈ u →
        (∀ R ∈ Γ, R.holds u) ∧
        (∀ τ, Request.real τ ∈ Γ → value τ u ∈ S) ∧
        (∀ τ, Request.relation τ ∈ Γ ∨ Request.graph τ ∈ Γ → value τ u ∈ T) := by
  obtain ⟨r, hr, h⟩ := master_exists hc p
  have hs : {τ | Request.real τ ∈ Γ}.Countable :=
    hc.preimage (show Function.Injective Request.real from fun _ _ e =>
      Request.real.inj e)
  have ht : {τ | Request.relation τ ∈ Γ ∨ Request.graph τ ∈ Γ}.Countable :=
    (hc.preimage (show Function.Injective Request.relation from fun _ _ e =>
      Request.relation.inj e)).union
      (hc.preimage (show Function.Injective Request.graph from fun _ _ e =>
        Request.graph.inj e))
  refine ⟨r, hr, _, _, hs.image (fun τ => read τ r), ht.image (fun τ => read τ r), ?_⟩
  intro u hu hm
  exact ⟨h.satisfies hu hm, fun τ hτ => ⟨τ, hτ, (h.real_value hτ hu hm).symm⟩,
    fun τ hτ => ⟨τ, hτ, (h.pair_value hτ hu hm).symm⟩⟩

end Idempotent_Ultrafilters.Forcing
