module

public import Idempotent_Ultrafilters.ProjectiveCoords
public import Idempotent_Ultrafilters.ProjectiveUnion

/-!
# Transfinite recursion for cube laws

Every stage receives a law on the union of its predecessors and the fixed
base, and adds the new coordinates by a one-step extension. At a limit the
union construction is used directly. No countable cofinality is needed.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace Idempotent_Ultrafilters.Law.Cube

variable {V E γ I : Type*} {A B : Set V}

theorem Preserves.reverse {p : Distribution A} {q : Distribution B}
    {h : A ⊆ B} (e : Preserves h p q) (h' : B ⊆ A) : Preserves h' q p := by
  unfold Preserves at *
  rw [← e, marginal_comp]
  exact Preserves.refl q

namespace System

variable {S : System V E γ} {v : Filter ℕ} [LinearOrder I]

/-- Join a chain, including a specified bottom law so that the empty
predecessor set and arbitrary limit stages are handled uniformly. -/
private theorem join {K : I → Set V} (hB : B ⊆ A)
    (hb : ∀ i, B ⊆ K i) (hk : ∀ i, K i ⊆ A)
    (hm : ∀ i j, i < j → K i ⊆ K j)
    (hc : ∀ x ∈ A, x ∈ B ∨ ∃ i, x ∈ K i)
    {p : Distribution B} {μ : ∀ i, Distribution (K i)}
    (ha : S.admissible A) (hp : S.Good v B p)
    (hg : ∀ i, S.Good v (K i) (μ i)) (hr : ∀ i, Preserves (hb i) p (μ i))
    (he : ∀ i j (e : i < j), Preserves (hm i j e) (μ i) (μ j)) :
    ∃ ν, S.Good v A ν ∧ Preserves hB p ν ∧ ∀ i, Preserves (hk i) (μ i) ν := by
  let L : Option I → Set V := fun t => t.elim B K
  let w : ∀ t, Distribution (L t)
    | none => p
    | some i => μ i
  have hd : Directed (· ⊆ ·) L := by
    rintro (_ | i) (_ | j)
    · exact ⟨none, Subset.rfl, Subset.rfl⟩
    · exact ⟨some j, hb j, Subset.rfl⟩
    · exact ⟨some i, Subset.rfl, hb i⟩
    · rcases lt_trichotomy i j with e | rfl | e
      · exact ⟨some j, hm _ _ e, Subset.rfl⟩
      · exact ⟨some i, Subset.rfl, Subset.rfl⟩
      · exact ⟨some i, Subset.rfl, hm _ _ e⟩
  have h : Projective L w := by
    rintro (_ | i) (_ | j) e
    · exact Preserves.refl p
    · exact hr j
    · exact (hr i).reverse e
    · rcases lt_trichotomy i j with hl | rfl | hl
      · exact he _ _ hl
      · exact Preserves.refl (μ i)
      · exact (he _ _ hl).reverse e
  have hsub : ∀ t, L t ⊆ A := by
    rintro (_ | i)
    · exact hB
    · exact hk i
  have hcover : ∀ x ∈ A, ∃ t, x ∈ L t := by
    intro x hx
    rcases hc _ hx with e | ⟨i, e⟩
    · exact ⟨none, e⟩
    · exact ⟨some i, e⟩
  have hgood : ∀ t, S.Good v (L t) (w t) := by
    rintro (_ | i)
    · exact hp
    · exact hg i
  obtain ⟨ν, hν, hw⟩ := limit h hd hsub hcover ha hgood
  exact ⟨ν, hν, hw none, fun i => hw (some i)⟩

/-- Transfinite iteration. The sets L i and K i are respectively the
coordinates available just before and immediately after stage i. -/
theorem tower [WellFoundedLT I] {K L : I → Set V}
    (hB : B ⊆ A) (hpre : ∀ i, B ⊆ L i) (hstep : ∀ i, L i ⊆ K i)
    (hpast : ∀ i j, i < j → K i ⊆ L j) (hpost : ∀ i, K i ⊆ A)
    (hcover : ∀ i x, x ∈ L i → x ∈ B ∨ ∃ j < i, x ∈ K j)
    (hfull : ∀ x ∈ A, x ∈ B ∨ ∃ i, x ∈ K i)
    {p : Distribution B} (ha : S.admissible A) (hp : S.Good v B p)
    (hal : ∀ i, S.admissible (L i))
    (hs : ∀ i, ∀ q, S.Good v (L i) q → ∃ r, S.Good v (K i) r ∧ Preserves (hstep i) q r) :
    ∃ ν, S.Good v A ν ∧ Preserves hB p ν := by
  classical
  have hb (i : I) : B ⊆ K i := (hpre i).trans (hstep i)
  have hm (i j : I) (e : i < j) : K i ⊆ K j := (hpast i j e).trans (hstep j)
  let Spec (i : I) (g : ∀ j, j < i → Distribution (K j)) (q : Distribution (K i)) :=
    S.Good v (K i) q ∧ Preserves (hb i) p q ∧ ∀ j (e : j < i), Preserves (hm j i e) (g j e) q
  let step (i : I) (g : ∀ j, j < i → Distribution (K j)) : Distribution (K i) :=
    if h : ∃ q, Spec i g q then Classical.choose h else ⟨Measure.dirac (fun _ => false), by infer_instance⟩
  let μ := wellFounded_lt.fix (C := fun i => Distribution (K i)) step
  have ok (i : I) : Spec i (fun j _ => μ j) (μ i) := by
    refine wellFounded_lt.induction (C := fun k : I => Spec k (fun j _ => μ j) (μ k)) i ?_
    · intro i ih
      have hcov (x : V) (hx : x ∈ L i) : x ∈ B ∨ ∃ j : Iio i, x ∈ K j.val := by
        rcases hcover i x hx with e | ⟨j, hj, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨⟨j, hj⟩, e⟩
      obtain ⟨q, hq, hq₀, hq₁⟩ := join (K := fun j : Iio i => K j.val)
        (μ := fun j => μ j.val) (hpre i) (fun j => hb j.val)
        (fun j => hpast _ i j.property) (fun j k e => hm j.val k.val e) hcov (hal i) hp
        (fun j => (ih _ j.property).1) (fun j => (ih _ j.property).2.1)
        (fun j k e => (ih _ k.property).2.2 j.val e)
      obtain ⟨r, hr, hqr⟩ := hs i q hq
      have hex : ∃ r, Spec i (fun j _ => μ j) r :=
        ⟨r, hr, hq₀.trans hqr, fun j hj => (hq₁ ⟨j, hj⟩).trans hqr⟩
      have eq : μ i = step i (fun j _ => μ j) := wellFounded_lt.fix_eq step i
      rw [eq]
      unfold step
      erw [dite_eq_left hex]
      exact Classical.choose_spec hex
  obtain ⟨ν, hν, he, _⟩ := join (μ := μ) hB hb hpost hm hfull ha hp
    (fun i => (ok i).1) (fun i => (ok i).2.1) (fun i j => (ok j).2.2 i)
  exact ⟨ν, hν, he⟩

/-- Apply the recursion to all lower sections of a well-order of terms. -/
theorem term_tower [WellFoundedLT I] {Z G : Type*}
    {D : System (Z ⊕ G × I) E γ}
    {p : Distribution (coords Z G (∅ : Set I))}
    (hp : D.Good v _ p)
    (ha : D.admissible (coords Z G (univ : Set I)))
    (hl : ∀ i : I, D.admissible (coords Z G (Iio i)))
    (hs : ∀ i : I, ∀ q, D.Good v (coords Z G (Iio i)) q →
      ∃ r, D.Good v (coords Z G (Iic i)) r ∧
        Preserves (coords_mono Iio_subset_Iic_self) q r) :
    ∃ ν, D.Good v (coords Z G (univ : Set I)) ν ∧
      Preserves (coords_mono (empty_subset univ)) p ν := by
  refine tower (K := fun i : I => coords Z G (Iic i)) (L := fun i => coords Z G (Iio i))
    (coords_mono (empty_subset _)) (fun _ => coords_mono (empty_subset _))
    (fun _ => coords_mono Iio_subset_Iic_self)
    (fun _ _ h => coords_mono (fun _ hx => lt_of_le_of_lt hx h))
    (fun _ => coords_mono (subset_univ _)) ?_ ?_ ha hp hl hs
  · rintro i (z | ⟨g,t⟩) hx
    · exact Or.inl trivial
    · exact Or.inr ⟨t,hx, show t ≤ t from le_rfl⟩
  · rintro (z | ⟨g,t⟩) _
    · exact Or.inl trivial
    · exact Or.inr ⟨t, show t ≤ t from le_rfl⟩

end System

end Idempotent_Ultrafilters.Law.Cube
