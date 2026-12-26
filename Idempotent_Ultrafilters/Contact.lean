module

public import Idempotent_Ultrafilters.EndpointIdeal
public import Mathlib.Data.Nat.Find

/-!
# Recovering two marginals by one interval partition

A locally finite contact assigns a finite neighborhood to each point and
has finite inverse fibers. A sparse increasing enumeration can be chosen
so the neighborhoods of its terms lie in successive finite intervals.
The construction works simultaneously for any two given contacts.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set Filter

abbrev Relation := ℕ → ℕ → Prop
abbrev Evaluation := Ultrafilter ℕ → Ultrafilter ℕ

def FiniteNeighbors (R : Relation) : Prop :=
  (∀ i, {j | R i j}.Finite) ∧ ∀ j, {i | R i j}.Finite

def reach (R : Relation) (C : Set ℕ) : Set ℕ := {j | ∃ i ∈ C, R i j}

def Contact (G : Indices) (q : Evaluation) (Y : Set ℕ) (R : Relation) : Prop :=
  ∀ C : Set ℕ, C ⊆ Y → C.Infinite → ∀ u ∈ G, C ∈ u → reach R C ∈ q u

variable {R T : Relation} {X Y : Set ℕ} {G : Indices} {q : Evaluation}

theorem FiniteNeighbors.or (h : FiniteNeighbors R) (g : FiniteNeighbors T) :
    FiniteNeighbors fun i j => R i j ∨ T i j :=
  ⟨fun i => (h.1 i).union (g.1 i), fun i => (h.2 i).union (g.2 i)⟩

private theorem next_interval (h : FiniteNeighbors R) (hy : Y.Infinite) (m : ℕ) :
    ∃ z ∈ Y, ∃ b : ℕ, m < z ∧ z < b ∧ ∀ j, R z j → m ≤ j ∧ j < b := by
  have hf : (⋃ j ∈ Iio m, {i | R i j}).Finite :=
    (finite_Iio m).biUnion (fun j _ => h.2 j)
  obtain ⟨z, ⟨hz, hn⟩, hzm⟩ := (hy.sdiff hf).exists_gt m
  obtain ⟨a, ha⟩ := (h.1 z).bddAbove
  refine ⟨z, hz, max a z + 1, hzm, by omega, ?_⟩
  intro j hj
  exact ⟨le_of_not_gt (fun he => hn (mem_biUnion (show j ∈ Iio m from he) hj)),
    Nat.lt_succ_of_le (le_trans (ha hj) (le_max_left _ _))⟩

structure Partition (Y : Set ℕ) (R : Relation) (f k : ℕ → ℕ) : Prop where
  inc : StrictMono f
  inside : ∀ i, f i ∈ Y
  mono : Monotone k
  retract : ∀ i, k (f i) = i
  finite : ∀ i, {j | k j = i}.Finite
  hit : ∀ i j, R (f i) j → k j = i

theorem FiniteNeighbors.partition (h : FiniteNeighbors R) (hy : Y.Infinite) :
    ∃ f k, Partition Y R f k := by
  choose z hz b h₁ h₂ h₃ using next_interval h hy
  let m := Nat.rec (motive := fun _ => ℕ) 0 fun _ a => b a
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun i => (h₁ (m i)).trans (h₂ _)
  have ex (j : ℕ) : ∃ i, j < m (i + 1) := ⟨j, (hm.id_le j).trans_lt (hm (Nat.lt_succ_self j))⟩
  let f (i : ℕ) := z (m i)
  let k (j : ℕ) := Nat.find (ex j)
  have hk (j : ℕ) : j < m (k j + 1) := Nat.find_spec (ex j)
  have hk' (i j : ℕ) (hl : m i ≤ j) (hr : j < m (i+1)) : k j = i :=
    (Nat.find_eq_iff (ex j)).mpr ⟨hr, fun l hl' => not_lt_of_ge
      ((hm.monotone (show l+1 ≤ i from hl')).trans hl)⟩
  refine ⟨f, k, ?_, fun i => hz (m i), ?_, fun i => hk' i _ (h₁ _).le (h₂ _), ?_, ?_⟩
  · exact strictMono_nat_of_lt_succ fun i =>
      (show f i < m (i+1) from h₂ _).trans (h₁ (m (i+1)))
  · intro a d had
    exact Nat.find_min' (ex a) (had.trans_lt (hk d))
  · intro i
    apply (finite_Iio (m (i+1))).subset
    intro j hj
    change k j = i at hj
    exact hj ▸ hk j
  · intro i j hj
    exact hk' i j (h₃ _ j hj).1 (h₃ _ j hj).2

/-- Closure under increasing embeddings of the whole index set. -/
def ShiftClosed (G : Indices) : Prop :=
  ∀ u ∈ G, ∀ f : ℕ → ℕ, StrictMono f → u.map f ∈ G

theorem Contact.recover (h : Contact G q Y R) (hg : Rich G) (hs : ShiftClosed G)
    {f k : ℕ → ℕ} (hf : StrictMono f) (hy : ∀ i, f i ∈ Y)
    (hk : ∀ i j, R (f i) j → k j = i) (u : Ultrafilter ℕ) (hu : u ∈ G) :
    (q (u.map f)).map k = u := by
  apply Ultrafilter.coe_le_coe.mp
  intro A ha
  have hv : f '' A ∈ u.map f := by
    rw [Ultrafilter.mem_map]
    exact mem_of_superset ha (subset_preimage_image f A)
  have hvG := hs u hu f hf
  have hsub : f '' A ⊆ Y := by
    rintro _ ⟨i, _, rfl⟩
    exact hy i
  have ht := h _ hsub (rich_infinite (hg.free _ hvG) hv) _ hvG hv
  apply mem_of_superset ht
  rintro j ⟨_, ⟨i, hi, rfl⟩, hj⟩
  change k j ∈ A
  rwa [hk i j hj]

/-- Recover the common image on the sparse reservoir, before reindexing.
No closure of the index class under shifts is needed for this form. -/
theorem Contact.images (h : Contact G q Y R) (hg : Rich G)
    {f k : ℕ → ℕ} (hp : Partition Y R f k)
    (u : Ultrafilter ℕ) (hu : u ∈ G) (hf : range f ∈ u) :
    (q u).map k = u.map k := by
  apply Ultrafilter.coe_le_coe.mp
  intro A ha
  have hc : range f ∩ k ⁻¹' A ∈ u := inter_mem hf ha
  have e : range f ∩ k ⁻¹' A ⊆ Y := by
    rintro _ ⟨⟨i, rfl⟩, _⟩
    exact hp.inside i
  have ht := h _ e (rich_infinite (hg.free _ hu) hc) u hu hc
  apply mem_of_superset ht
  rintro j ⟨_, ⟨⟨i, rfl⟩, hi⟩, hj⟩
  change k j ∈ A
  change k (f i) ∈ A at hi
  rwa [hp.hit i j hj, ← hp.retract i]

/-- The decision hypothesis on the original family is local to a cone X. -/
structure LocalIdempotent (G : Indices) (q : Evaluation) (X : Set ℕ) : Prop where
  value : ∀ u ∈ G, X ∈ u → Free (q u) ∧ Idempotent (q u)
  decide : ∀ u ∈ G, X ∈ u → ∀ A ∈ q u, ∃ C ∈ u, ∀ w ∈ G, C ∈ w → A ∈ q w

def endpoint (q : Evaluation) (e : Word → ℕ) : Evaluation := fun u => ((q u).map decode).map e

/-- Reindex the family to the sparse reservoir and then apply the same interval
partition to all binary positions in every word. -/
theorem LocalIdempotent.align (h : LocalIdempotent G q X)
    (hg : Rich G) (hs : ShiftClosed G) (hy : Y.Infinite) (hx : Y ⊆ X)
    (hr : FiniteNeighbors R) (ht : FiniteNeighbors T)
    (hl : Contact G (endpoint q lo) Y R) (hh : Contact G (endpoint q hi) Y T) :
    ∃ p, Aligned G p ∧ LocallyDecided G p := by
  obtain ⟨f, k, hp⟩ := (hr.or ht).partition hy
  let p : WordFamily := fun u => ((q (u.map f)).map decode).map (compress k)
  have hf (u : Ultrafilter ℕ) : X ∈ u.map f := by
    rw [Ultrafilter.mem_map]
    exact univ_mem' fun i => hx (hp.inside i)
  refine ⟨p, ?_, ?_⟩
  · intro u hu
    have el : (p u).map lo = u := by
      have he := hl.recover hg hs hp.inc hp.inside (k := k)
        (fun i j e => hp.hit i j (Or.inl e)) u hu
      unfold p
      rw [Ultrafilter.map_map, show lo ∘ compress k = k ∘ lo from funext (lo_compress hp.mono),
        ← Ultrafilter.map_map]
      exact he
    have eh : (p u).map hi = u := by
      have he := hh.recover hg hs hp.inc hp.inside (k := k)
        (fun i j e => hp.hit i j (Or.inr e)) u hu
      unfold p
      rw [Ultrafilter.map_map, show hi ∘ compress k = k ∘ hi from funext (hi_compress hp.mono),
        ← Ultrafilter.map_map]
      exact he
    obtain ⟨hfree, hid⟩ := h.value _ (hs u hu f hp.inc) (hf u)
    have hfree' : Free ((p u).map lo) := el.symm ▸ hg.free u hu
    exact ⟨(ordered_decode hfree hid).compress_map k hfree', el, eh⟩
  · intro u hu A ha
    obtain ⟨C, hc, hdec⟩ := h.decide _ (hs u hu f hp.inc) (hf u)
      (decode ⁻¹' (compress k ⁻¹' A)) ha
    exact ⟨f ⁻¹' C, hc, fun w hw hw' => hdec _ (hs w hw f hp.inc) hw'⟩

theorem LocalIdempotent.passing (h : LocalIdempotent G q X)
    (hg : Rich G) (hs : ShiftClosed G) (hy : Y.Infinite) (hx : Y ⊆ X)
    (hr : FiniteNeighbors R) (ht : FiniteNeighbors T)
    (hl : Contact G (endpoint q lo) Y R) (hh : Contact G (endpoint q hi) Y T) :
    ∃ J, Passing J ∧ ∀ A, A ∉ J → ∃ s ∈ A, A ∩ sec A s ∉ J := by
  obtain ⟨p, hp, hd⟩ := h.align hg hs hy hx hr ht hl hh
  exact ⟨nullIdeal G p, passing_of_aligned hg hp hd, hp.returns⟩

end Idempotent_Ultrafilters.Words
