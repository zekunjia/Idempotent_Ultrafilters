module

public import Idempotent_Ultrafilters.RamseyTable

/-!
# From a restricted Ramsey uniformization principle to contact

Local decisions are the only forcing-style input needed to turn a failure
of contact into a dense supply of avoiding refinements. Uniformization
is required only for these refinements; the selector must have Ramsey
prefix tests. Fusion and the two-input argument then contradict freeness.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Words

open Set Filter

structure LocalFree (G : Indices) (q : Evaluation) (X : Set ℕ) : Prop where
  free : ∀ u ∈ G, X ∈ u → Free (q u)
  decide : ∀ u ∈ G, X ∈ u → ∀ A ∈ q u, ∃ C ∈ u, ∀ w ∈ G, C ∈ w → A ∈ q w

/-- An infinite subcondition E on which every evaluation rejects its band
neighborhood, using the band of the original condition D. -/
def Rejects (G : Indices) (q : Evaluation) (D E : Set ℕ) : Prop :=
  E ⊆ D ∧ E.Infinite ∧ ∀ u ∈ G, E ∈ u → reach (band D) E ∉ q u

/-- Restricted uniformization, stated separately from all ultrafilter laws.
Only if avoiding refinements are everywhere available below W do we require
a selector, and only after possibly thinning W further. -/
def Uniformizes (G : Indices) (q : Evaluation) (X : Set ℕ) : Prop :=
  ∀ W ⊆ X, W.Infinite →
    (∀ D ⊆ W, D.Infinite → ∃ E, Rejects G q D E) →
    ∃ Y ⊆ W, Y.Infinite ∧ ∃ β : Selector, RamseyReads Y β ∧
      ∀ D ⊆ Y, D.Infinite → Rejects G q D (β D)

variable {G : Indices} {q : Evaluation} {W X Y : Set ℕ}

private theorem LocalFree.avoid (h : LocalFree G q X) (hg : Rich G)
    (hsub : W ⊆ X) (hn : ¬ Contact G q W (band W)) :
    ∃ E, Rejects G q W E := by
  unfold Contact at hn
  push Not at hn
  obtain ⟨C, hc, _, u, hu, he, hn⟩ := hn
  obtain ⟨B, hb, he'⟩ := h.decide u hu (mem_of_superset he (hc.trans hsub))
    _ (Ultrafilter.compl_mem_iff_notMem.mpr hn)
  refine ⟨C ∩ B, inter_subset_left.trans hc, rich_infinite (hg.free u hu) (inter_mem he hb), ?_⟩
  intro w hw' ew hm
  apply Ultrafilter.compl_mem_iff_notMem.mp (he' w hw' (mem_of_superset ew inter_subset_right))
  apply mem_of_superset hm
  rintro j ⟨i, hi, hj⟩
  exact ⟨i, hi.1, hj⟩

private theorem LocalFree.no_table (h : LocalFree G q X) (hg : Rich G)
    (hsub : Y ⊆ X) (hy : Y.Infinite) {t : Table}
    (ha : ∀ D ⊆ Y, D.Infinite → Rejects G q D (selected t D)) : False := by
  have ht : Selects t Y := fun D hd hi => (ha D hd hi).2.1
  obtain ⟨D, E, hd, he, hi, hj, _, hs, b, hb⟩ := ht.two_inputs hy
  obtain ⟨u, hu, hm⟩ := hg.dense _ hs
  obtain ⟨huD, huE⟩ := inter_mem_iff.mp hm
  have hx := mem_of_superset huD (Subset.trans (ha D hd hi).1 (hd.trans hsub))
  have hf := h.free u hu hx
  have hm' : reach (band D) (selected t D) ∪ reach (band E) (selected t E) ∈ q u :=
    mem_of_superset (hf.tail b) hb
  exact (Ultrafilter.union_mem_iff.mp hm').elim
    ((ha D hd hi).2.2 _ hu huD) ((ha E he hj).2.2 _ hu huE)

/-- Contact is dense in every cone for which the uniformization hypotheses
hold. The proof does not choose a single privileged index. -/
theorem LocalFree.contact (h : LocalFree G q X) (hg : Rich G)
    (hr : Uniformizes G q X) (hsub : W ⊆ X) (hw : W.Infinite) :
    ∃ Y ⊆ W, Y.Infinite ∧ ∃ R, FiniteNeighbors R ∧ Contact G q Y R := by
  by_contra! hn
  have aux (D : Set ℕ) (hd : D ⊆ W) (hi : D.Infinite) : ∃ E, Rejects G q D E :=
    h.avoid hg (hd.trans hsub) (hn _ hd hi _ (band_finite hi))
  obtain ⟨V, hv, hvi, β, hβ, hs⟩ := hr W hsub hw aux
  obtain ⟨Y, hy, hyi, t, ht⟩ := hβ.table hvi fun D hd hi => (hs D hd hi).1
  refine h.no_table hg (hy.trans (hv.trans hsub)) hyi (t := t) ?_
  intro D hd hi
  rw [ht D hd hi]
  exact hs D (hd.trans hy) hi

theorem LocalIdempotent.low_local (h : LocalIdempotent G q X) :
    LocalFree G (endpoint q lo) X := by
  refine ⟨?_, fun u hu hx A ha => h.decide u hu hx (decode ⁻¹' (lo ⁻¹' A)) ha⟩
  intro u hu hx
  obtain ⟨hf, hi⟩ := h.value u hu hx
  exact (ordered_decode hf hi).1

theorem LocalIdempotent.high_local (h : LocalIdempotent G q X) :
    LocalFree G (endpoint q hi) X := by
  refine ⟨?_, fun u hu hx A ha => h.decide u hu hx (decode ⁻¹' (hi ⁻¹' A)) ha⟩
  intro u hu hx
  obtain ⟨hf, hi'⟩ := h.value u hu hx
  exact (ordered_decode hf hi').high_free

/-- From local idempotence, rich shift-closed indices, and the restricted
Ramsey selectors for the two marginal families, construct a passing ideal
on *all* masks. -/
theorem LocalIdempotent.passing_of_ramsey (h : LocalIdempotent G q X)
    (hg : Rich G) (hs : ShiftClosed G) (hx : X.Infinite)
    (hl : Uniformizes G (endpoint q lo) X) (hh : Uniformizes G (endpoint q hi) X) :
    ∃ J, Passing J ∧ ∀ A, A ∉ J → ∃ s ∈ A, A ∩ sec A s ∉ J := by
  obtain ⟨Y, hy, hyi, R, hr, hc⟩ := h.low_local.contact hg hl Subset.rfl hx
  obtain ⟨Z, hz, hzi, T, ht, hd⟩ := h.high_local.contact hg hh hy hyi
  exact h.passing hg hs hzi (hz.trans hy) hr ht
    (fun C hC => hc C (hC.trans hz)) hd

end Idempotent_Ultrafilters.Words
