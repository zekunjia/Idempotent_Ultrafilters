module

public import Idempotent_Ultrafilters.RamseyChain

/-! # A common internal table for an entire cone of inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Ramp
open Set

variable {g : V} {Z Y s E : Set ℕ}

def Above (s : Set ℕ) (j : ℕ) := ∀ a ∈ s, a < j

def Ready (M : Set V) (g : V) (Z : Set ℕ) :=
  ∀ s ∈ reals M, s.Finite → s ⊆ Z →
    ∃ B, Hom M g s B ∧ ∀ j ∈ Z, Above s j → j ∈ B

theorem prepare (h : TransitiveZF M) (hc : DependentChoice M) (hr : RamseyDomain M)
    (hg : g ∈ M) (hf : Functional g) (hy : Y ∈ reals M) (hi : Y.Infinite) :
    ∃ Z ∈ reals M, Z ⊆ Y ∧ Z.Infinite ∧ Ready M g Z := by
  obtain ⟨A,ha,ea,ia,ho⟩ := thin h hr hg hf (empty_real h) hy hi
  obtain ⟨B,hu,e0,_,hstep⟩ := chain h hc hr hg hf ha ia
  unfold Refine at hstep
  choose f hm hb hlt hhs using hstep
  have mono : StrictMono f := strictMono_nat_of_lt_succ (fun i => hlt i _ (hm (i+1)).1)
  have anti : Antitone B := antitone_nat_of_succ_le hb
  have sub : range f ⊆ A := by
    rw [← e0]
    rintro _ ⟨i,rfl⟩
    exact anti (Nat.zero_le i) (hm i).1
  refine ⟨_,minima h hu hm,sub.trans ea,infinite_range_of_injective mono.injective,?_⟩
  intro s hs hs' se
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨A,ho,fun _ hj _ => sub hj⟩
  have hm' := Nat.sSup_mem hne hs'.bddAbove
  have hmax : ∀ {j}, j ∈ s → j ≤ sSup s := fun hj => le_csSup hs'.bddAbove hj
  obtain ⟨n,en⟩ := se hm'
  refine ⟨B (n+1),hhs n s hs (fun _ hj => (hmax hj).trans en.ge),?_⟩
  rintro _ ⟨i,rfl⟩ hi'
  exact anti (Nat.succ_le_of_lt (mono.lt_iff_lt.mp (hi' _ (en.symm ▸ hm')))) (hm i).1

def tab (M : Set V) (g : V) (Z : Set ℕ) : Words.Table := fun s =>
  ∃ E ∈ reals M, E ⊆ Z ∧ E.Infinite ∧ (∀ j ∈ E, Above s j) ∧ Selects g s E

theorem tab_mem (h : TransitiveZF M) (hg : g ∈ M) (hf : Functional g)
    (hz : Z ∈ reals M) : family {s ∈ reals M | tab M g Z s} ∈ M := by
  apply byRule h (tab M g Z)
  unfold tab
  apply exReal h
  have e := (first M 1).toReal h
  have z : RealTerm M (fun _ : Env 2 => Z) := Term.param hz
  have s := ((first M 0).toReal h).weaken
  refine (subsetReal h e z).and ((infinite_def h e).and
    (Definable.and ?_ (selects_def h hg hf s e)))
  apply allNat h
  have j := (first M 2).num h
  apply (FilterTest.digit j e.weaken).imp
  unfold Above
  apply allNat h
  have a := (first M 3).num h
  exact (FilterTest.digit a s.weaken.weaken).imp ((a.mem j.lift).congr fun _ _ => nat_mem)

theorem Ready.tab_iff (hr : Ready M g Z) (hs : s ∈ reals M) (hfin : s.Finite) (se : s ⊆ Z)
    (he : E ∈ reals M) (ez : E ⊆ Z) (hi : E.Infinite) (hw : ∀ j ∈ E, Above s j) :
    tab M g Z s ↔ Selects g s E := by
  obtain ⟨B,hb,hcover⟩ := hr _ hs hfin se
  refine ⟨?_,fun ht => ⟨E,he,ez,hi,hw,ht⟩⟩
  rintro ⟨D,hd,dz,di,dw,ht⟩
  exact (hb E he (fun _ hj => hcover _ (ez hj) (hw _ hj)) hi).mpr
    ((hb D hd (fun _ hj => hcover _ (dz hj) (dw _ hj)) di).mp ht)

theorem Ready.read (hr : Ready M g Z) (h : TransitiveZF M) (hf : Functional g)
    {D A : Set ℕ} (hd : D ∈ reals M) (dz : D ⊆ Z) (di : D.Infinite)
    (ha : ZFSet.pair (real D) (real A) ∈ g) (ad : A ⊆ D) :
    Words.selected (tab M g Z) D = A := by
  ext i
  change i ∈ D ∧ tab M g Z (D ∩ Iio i) ↔ i ∈ A
  by_cases hi : i ∈ D
  · let E := D ∩ {j | i ≤ j}
    have hi' : MinAt E i := ⟨⟨hi,Nat.le_refl i⟩,fun _ hj => hj.2⟩
    have ei : E.Infinite := (di.sdiff (finite_Iio i)).mono
      (show D \ Iio i ⊆ E from fun _ hj => ⟨hj.1,Nat.le_of_not_lt hj.2⟩)
    have hu : D ∩ Iio i ∪ E = D := by
      ext j
      exact ⟨fun x => x.elim And.left And.left,fun hj =>
        (lt_or_ge j i).elim (fun hji => Or.inl ⟨hj,hji⟩) (fun hij => Or.inr ⟨hj,hij⟩)⟩
    have hio : Iio i ∈ reals M := by
      simpa only [show {j : ℕ | i ≤ j}ᶜ = Iio i by ext; simp] using
        compl_mem_reals h (tail_mem_reals h i)
    rw [and_iff_right hi, hr.tab_iff (inter_mem_reals h hd hio)
      ((finite_Iio i).subset inter_subset_right) (inter_subset_left.trans dz)
      (inter_mem_reals h hd (tail_mem_reals h i)) (inter_subset_left.trans dz)
      ei (fun _ hj _ hb => lt_of_lt_of_le hb.2 hj.2)]
    unfold Selects
    rw [hu,hf.apply_eq ha]
    refine ⟨?_,fun hia => ⟨i,hi',mem_real.mpr hia⟩⟩
    rintro ⟨j,hj,hja⟩
    have e := le_antisymm (hi'.2 _ hj.1) (hj.2 _ hi'.1)
    exact e.symm ▸ mem_real.mp hja
  · exact iff_of_false (fun h' => hi h'.1) (fun h' => hi (ad h'))

end Ramp

end Idempotent_Ultrafilters.Universe
