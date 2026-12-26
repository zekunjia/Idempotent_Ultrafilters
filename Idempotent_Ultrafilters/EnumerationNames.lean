module

public import Idempotent_Ultrafilters.Enumeration

/-!
# Simultaneous decisions of names in the enumeration order

For a name given by arbitrary sets of witnesses, a condition can fix
the entire value on its cone. It can also put that value in the sequence
before any further extension. This concerns evaluations by filters on the
given partial order, without a model-theoretic forcing assumption.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Enumeration

structure IsFilter (G : Set Cond) : Prop where
  nonempty : G.Nonempty
  directed : DirectedOn (· ≥ ·) G
  upward : ∀ {p q}, p ∈ G → p ≤ q → q ∈ G

theorem principal (p : Cond) : IsFilter (Ici p) :=
  ⟨⟨p,mem_Ici.mpr le_rfl⟩, fun _ h _ k => ⟨p,mem_Ici.mpr le_rfl,h,k⟩,
    fun h e => mem_Ici.mpr ((mem_Ici.mp h).trans e)⟩

theorem dense_sequence (D : ℕ → Set Cond) (h : ∀ n, Dense (D n)) (p : Cond) :
    ∃ r ≤ p, ∀ n, ∃ q ∈ D n, r ≤ q := by
  choose step hs he using fun n q => h n q
  let run := Nat.rec (motive := fun _ => Cond) p step
  have hm : Antitone run := antitone_nat_of_succ_le fun _ => he _ _
  obtain ⟨r, hr⟩ := closed run hm
  exact ⟨r, hr 0, fun n => ⟨run (n+1), hs n (run n), hr (n+1)⟩⟩

/-- Countably many dense sets can be met by a single principal filter. -/
theorem generic_countable {𝒟 : Set (Set Cond)} (hc : 𝒟.Countable)
    (hd : ∀ D ∈ 𝒟, Dense D) (p : Cond) :
    ∃ r ≤ p, ∀ G, IsFilter G → r ∈ G → ∀ D ∈ 𝒟, Meets G D := by
  obtain ⟨f,hf⟩ := (hc.insert univ).exists_eq_range (insert_nonempty _ _)
  have h (n : ℕ) : Dense (f n) := by
    have hn : f n ∈ insert univ 𝒟 := hf.symm ▸ mem_range_self n
    rcases hn with e | e
    · rw [e]
      exact fun q => ⟨q,trivial,le_rfl⟩
    · exact hd _ e
  obtain ⟨r,hr,he⟩ := dense_sequence f h p
  refine ⟨r,hr,fun G hg e D hD => ?_⟩
  have hm : D ∈ range f := by rw [← hf]; exact Or.inr hD
  obtain ⟨n,rfl⟩ := hm
  obtain ⟨q,hq,hqr⟩ := he n
  exact ⟨q,hg.upward e hqr,hq⟩

abbrev Name := ℕ → Set Cond

def value (τ : Name) (G : Set Cond) : Real := {n | Meets G (τ n)}

def fixes (D : Set Cond) : Set Cond :=
  {p | ∀ G, IsFilter G → p ∈ G → (Meets G D ↔ Meets (Ici p) D)}

theorem dense_fixes (D : Set Cond) : Dense (fixes D) := by
  intro p
  by_cases h : ∃ q ≤ p, Meets (Ici q) D
  · obtain ⟨q,hq,r,hr,hD⟩ := h
    exact ⟨q,fun _ hg e => iff_of_true ⟨r,hg.upward e hr,hD⟩ ⟨r,hr,hD⟩,hq⟩
  · refine ⟨p,fun G hg e => iff_of_false ?_ (fun a => h ⟨p,le_rfl,a⟩),le_rfl⟩
    rintro ⟨q,hq,hd⟩
    obtain ⟨r,_,hrp,hrq⟩ := hg.directed p e q hq
    exact h ⟨r,hrp,q,hrq,hd⟩

def resolved (τ : Name) : Set Cond :=
  {p | ∀ G, IsFilter G → p ∈ G → value τ G = value τ (Ici p)}

theorem dense_resolved (τ : Name) : Dense (resolved τ) := by
  intro p
  obtain ⟨r,hr,he⟩ := dense_sequence (fun n => fixes (τ n)) (fun _ => dense_fixes _) p
  refine ⟨r,fun G hg e => Set.ext fun n => ?_,hr⟩
  obtain ⟨q,hq,hqr⟩ := he n
  exact (hq G hg (hg.upward e hqr)).trans (hq (Ici r) (principal r) hqr).symm

/-- A single extension decides every digit and lists the resulting real. -/
theorem decide_name (τ : Name) (p : Cond) :
    ∃ q ≤ p, ∃ a ∈ q.carrier, ∀ G, IsFilter G → q ∈ G → value τ G = a := by
  obtain ⟨r,hr,hrp⟩ := dense_resolved τ p
  obtain ⟨q,hq,hqr⟩ := dense_contains (value τ (Ici r)) r
  exact ⟨q,hqr.trans hrp,_,hq,fun G hg e => hr G hg (hg.upward e hqr)⟩

theorem named_in_scope {G} (hg : IsFilter G) (τ : Name)
    (hm : Meets G {q | ∃ a ∈ q.carrier, ∀ F, IsFilter F → q ∈ F → value τ F = a}) :
    value τ G ∈ scope G := by
  obtain ⟨q,hq,a,ha,he⟩ := hm
  rw [he G hg hq]
  exact mem_scope.mpr ⟨q,hq,ha⟩

end Idempotent_Ultrafilters.Enumeration
