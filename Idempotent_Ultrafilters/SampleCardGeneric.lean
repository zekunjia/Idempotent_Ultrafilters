module

public import Idempotent_Ultrafilters.SampleCardGood
public import Idempotent_Ultrafilters.SampleMenuFilter

/-! # Compatible readings and the generic filter they generate -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  {z L U : V} {s : ℕ → V} {T : MenuTable} {f : ℕ → ℕ}

theorem Represents.valid_iff (rep : Represents N z L U T) (hs : ∀ i, s i ∈ U) :
    (T.menu s).Valid f ↔ ∀ i j, S.Overlap (option (s i) (f i)) (option (s j) (f j)) :=
  forall_congr' fun i => forall_congr' fun j =>
    (T.menu_compat s i (f i) j (f j)).trans (rep.compatible _ (hs i) _ (hs j) _ _)

/-- A complete list of requests turns every valid coded selection into
a ground-generic filter whose labels belong to the outer model. -/
theorem generic_of_valid (h : TransitiveZF B) (N : SampleNames S)
    (good : ∀ i, Good N z L (s i)) (hs : ∀ i, s i ∈ U)
    (rep : Represents N z L U T) (full : Full N s)
    (hw : TransitiveZF W) (sub : B ⊆ W) (ms : omegaGraph s ∈ W)
    (mf : MapCode W f) (vf : (T.menu s).Valid f) :
    ∃ H, S.GroundGeneric H ∧ S.labels H ∈ W ∧
      ∀ i, ∃ p ∈ H, S.code p = option (s i) (f i) := by
  choose p ep using fun i => (S.elements _).mp ((good i).2.2.1.1 (f i))
  have ok (i j) : Site.Together (p i) (p j) := by
    rw [← S.overlap_iff,ep,ep]
    exact (rep.valid_iff hs).mp vf i j
  have hit (t) (ht : t ∈ B) (hd : Dense {q | S.code q ∈ t}) : ∃ i, S.code (p i) ∈ t := by
    obtain ⟨i,hi⟩ := full.dense t ht hd
    exact ⟨i,(ep i).symm ▸ hi (f i)⟩
  have mp : omegaGraph (fun i => S.code (p i)) ∈ W := by
    rw [show (fun i => S.code (p i)) = (fun i => option (s i) (f i)) from funext ep]
    have n := (first W 0).num hw
    exact omegaGraph_of_term hw (option_term hw (Diagonal.term hw ms n) (apply_number hw mf n))
  exact ⟨_,S.generic_choices h ok hit,S.labels_choices h hw sub mp,
    fun i => ⟨p i,⟨i,le_rfl⟩,ep i⟩⟩

/-- Conversely a common filter already witnesses pairwise compatibility,
without completeness or internality of the listing or the selections. -/
theorem valid_of_generic (hs : ∀ i, s i ∈ U) (rep : Represents N z L U T)
    {H : Set I} (hg : S.GroundGeneric H)
    (hit : ∀ i, ∃ p ∈ H, S.code p = option (s i) (f i)) : (T.menu s).Valid f := by
  apply (rep.valid_iff hs).mpr
  intro i j
  obtain ⟨p,hp,ep⟩ := hit i
  obtain ⟨q,hq,eq⟩ := hit j
  obtain ⟨r,_,rp,rq⟩ := hg.1.common hp hq
  rw [← ep,← eq,S.overlap_iff]
  exact ⟨r,rp,rq⟩

end Idempotent_Ultrafilters.Universe.Sample.Card
