module

public import Idempotent_Ultrafilters.CountableGround
public import Idempotent_Ultrafilters.Contact

/-!
# Relabeling reservoirs and their names

An increasing injection identifies the reservoir preorder with the
subpreorder of reservoirs contained in its range. For any countable family
of relabelings one can meet all the transported requirements at once.
The resulting index class is closed under the specified relabelings when
they contain the identity and are closed under composition.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Forcing

open Set Filter

variable {f : ℕ → ℕ} {p q : Cond} {u : Ultrafilter ℕ}

def imageCond (hf : StrictMono f) (p : Cond) : Cond :=
  ⟨f '' p.val, p.infinite.image hf.injective.injOn⟩

theorem image_le (hf : StrictMono f) :
    imageCond hf p ≤ imageCond hf q ↔ p ≤ q := by
  constructor
  · intro h
    apply ((Cond.finite h).preimage hf.injective.injOn).subset
    rintro i ⟨hi, hn⟩
    refine ⟨mem_image_of_mem f hi, ?_⟩
    rintro ⟨j, hj, he⟩
    exact hn ((hf.injective he) ▸ hj)
  · intro h
    apply ((Cond.finite h).image f).subset
    rintro _ ⟨⟨i, hi, rfl⟩, hn⟩
    exact ⟨i, ⟨hi, fun e => hn (mem_image_of_mem f e)⟩, rfl⟩

/-- Take the inverse image of a condition contained in the range. -/
def inverseCond (f : ℕ → ℕ) (p : Cond) (h : p.val ⊆ range f) : Cond :=
  ⟨f ⁻¹' p.val, by
    intro hn
    apply p.infinite
    rw [← image_preimage_eq_of_subset h]
    exact hn.image f⟩

theorem Cond.ext {p q : Cond} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  congr

def coneIso (hf : StrictMono f) :
    Cond ≃o {p : Cond // p.val ⊆ range f} where
  toFun p := ⟨imageCond hf p, image_subset_range _ _⟩
  invFun p := inverseCond f p.val p.property
  left_inv _ := Cond.ext (preimage_image_eq _ hf.injective)
  right_inv p := Subtype.ext (Cond.ext (image_preimage_eq_of_subset p.property))
  map_rel_iff' := image_le hf

theorem free_map (hf : StrictMono f) (hu : Free u) : Free (u.map f) := by
  intro i hi
  exact infinite_mem hu (show f ⁻¹' {i} ∈ u from hi)
    ((finite_singleton _).preimage hf.injective.injOn)

def pull (hf : StrictMono f) (D : Set Cond) : Set Cond :=
  {p | Above (imageCond hf p) D}

theorem Dense.pullback (hf : StrictMono f) {D : Set Cond} (hd : Dense D) :
    Dense (pull hf D) := by
  intro p
  obtain ⟨q, hq, he⟩ := hd (imageCond hf p)
  have hc : Compatible q (imageCond hf p) := ⟨q, le_rfl, he⟩
  let s : Cond := ⟨_, compatible_iff.mp hc⟩
  have hs : s.val ⊆ range f := inter_subset_right.trans (image_subset_range f p.val)
  let r := inverseCond f s hs
  have eq : (imageCond hf r).val = s.val := image_preimage_eq_of_subset hs
  refine ⟨r, ⟨q, hq, Cond.of_subset ?_⟩, (image_le hf).mp (Cond.of_subset ?_)⟩
  · rw [eq]
    exact inter_subset_left
  · rw [eq]
    exact inter_subset_right

theorem meets_pull (hf : StrictMono f) (hu : Free u) (D : Set Cond) :
    Meets u (pull hf D) ↔ Meets (u.map f) D := by
  constructor
  · rintro ⟨p, ⟨q, hq, he⟩, hp⟩
    have hi : (imageCond hf p).val ∈ u.map f := by
      rw [Ultrafilter.mem_map]
      exact mem_of_superset hp (subset_preimage_image f _)
    exact ⟨q, hq, upward (free_map hf hu) hi he⟩
  · rintro ⟨q, hq, hm⟩
    have hs : f ⁻¹' q.val ∈ u := hm
    let p : Cond := ⟨_, infinite_mem hu hs⟩
    exact ⟨p, ⟨q, hq, Cond.of_subset (image_preimage_subset f _)⟩, hs⟩

theorem value_pull {I : Type} (hf : StrictMono f) (hu : Free u) (τ : Name I) :
    value (fun i => pull hf (τ i)) u = value τ (u.map f) :=
  Set.ext fun i => meets_pull hf hu (τ i)

theorem Generic.map {𝒟 : Set (Set Cond)} (hf : StrictMono f)
    (h : Generic (pull hf '' 𝒟) u) : Generic 𝒟 (u.map f) :=
  ⟨free_map hf h.1, fun D hd => (meets_pull hf h.1 D).mp
    (h.2 _ (mem_image_of_mem _ hd))⟩

structure Relabelings (M : Set (ℕ → ℕ)) : Prop where
  countable : M.Countable
  monotone : ∀ f ∈ M, StrictMono f
  identity : id ∈ M
  comp : ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M

def indices (M : Set (ℕ → ℕ)) (Γ : Set Request) : Words.Indices :=
  {u | ∀ f ∈ M, Generic (Request.test '' Γ) (u.map f)}

variable {M : Set (ℕ → ℕ)} {Γ : Set Request}

theorem Relabelings.generic (hm : Relabelings M) (h : u ∈ indices M Γ) :
    Generic (Request.test '' Γ) u := by
  simpa only [Ultrafilter.map_id] using h id hm.identity

theorem Relabelings.shift (hm : Relabelings M) (h : u ∈ indices M Γ)
    (e : f ∈ M) : u.map f ∈ indices M Γ := by
  intro g hg
  rw [Ultrafilter.map_map]
  exact h _ (hm.comp g hg f e)

theorem Relabelings.rich (hm : Relabelings M) (hc : Γ.Countable) :
    Words.Rich (indices M Γ) := by
  refine ⟨fun _ h => (hm.generic h).1, ?_⟩
  intro C hi
  let _ : Countable M := hm.countable
  let _ : Countable Γ := hc
  let D (i : M × Γ) := pull (hm.monotone _ i.1.property) i.2.val.test
  have hd (i) : Dense (D i) := Dense.pullback _ (Request.dense_test _)
  obtain ⟨r, hr, he⟩ := dense_countable D hd ⟨C, hi⟩
  obtain ⟨u, hu, hu'⟩ := free_below r
  refine ⟨u, ?_, upward hu hu' hr⟩
  intro g hg
  refine ⟨free_map (hm.monotone _ hg) hu, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨p, hp, e⟩ := he (⟨g, hg⟩, ⟨R, hR⟩)
  exact (meets_pull (hm.monotone _ hg) hu R.test).mp ⟨p, hp, upward hu hu' e⟩

/-- A membership presentation by a name supplies the local decision clause
for a family of idempotents on a cone, by taking the witnessing condition
itself as the deciding reservoir. -/
theorem local_of_name {G : Words.Indices} {X : Set ℕ} {q : Words.Evaluation}
    (τ : Name (Set ℕ)) (h : ∀ u ∈ G, ∀ A, A ∈ q u ↔ A ∈ value τ u)
    (hi : ∀ u ∈ G, X ∈ u → Free (q u) ∧ Idempotent (q u)) :
    Words.LocalIdempotent G q X := by
  refine ⟨hi, ?_⟩
  intro u hu _ A ha
  obtain ⟨p, hp, hm⟩ := (h u hu A).mp ha
  exact ⟨p.val, hm, fun w hw he => (h w hw A).mpr ⟨p, hp, he⟩⟩

end Idempotent_Ultrafilters.Forcing
