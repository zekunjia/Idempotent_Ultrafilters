module

public import Idempotent_Ultrafilters.RamseyDomain
public import Idempotent_Ultrafilters.UniverseTwoStep

/-!
# Stems and several colors on internal Ramsey domains

Finite colorings require no invariance. Countably many binary tests can
be made simultaneously constant if deleting finitely many points does
not alter any answer. Without this qualification the minimum of an
infinite set is a counterexample to countable-color homogeneity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {A s : Set ℕ}

namespace RamseyDomain

theorem stem (hr : RamseyDomain M) (h : TransitiveZF M) {X : Mixed.Family}
    (hx : family X ∈ M) (hs : s.Finite) (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ (∀ i ∈ s, ∀ j ∈ B, i < j) ∧
      ∀ E ∈ reals M, E ⊆ B → E.Infinite → (s ∪ E ∈ X ↔ s ∪ B ∈ X) := by
  have ht : RealTerm M (fun _ : Env 1 => s) := Term.param (Two.finite_real h hs)
  have hyp : family {E ∈ reals M | s ∪ E ∈ X} ∈ M :=
    byRule h (fun E => s ∪ E ∈ X)
      (((Ramp.join h ht ((first M 0).toReal h)).mem (Term.param hx)).congr
        fun _ _ => mem_family)
  obtain ⟨n,hn⟩ := hs.bddAbove
  obtain ⟨B,hb,bs,bi,he⟩ := hr _ hyp _
    (diff_real h ha (Two.finite_real h (finite_Iic n))) (hi.sdiff (finite_Iic n))
  refine ⟨B,hb,bs.trans sdiff_subset,bi,?_,?_⟩
  · exact fun _ hx' _ hy => lt_of_le_of_lt (hn hx') (lt_of_not_ge (bs hy).2)
  · exact fun E hm es ei =>
      (and_iff_right hm).symm.trans ((he E hm es ei).trans (and_iff_right hb))

theorem finite_tests (hr : RamseyDomain M) {ι : Type*} {L : Set ι} (hf : L.Finite)
    {X : ι → Mixed.Family} (hx : ∀ i ∈ L, family (X i) ∈ M)
    (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧
      ∀ i ∈ L, ∀ E ∈ reals M, E ⊆ B → E.Infinite → (E ∈ X i ↔ B ∈ X i) := by
  classical
  induction L, hf using Finite.induction_on with
  | empty => exact ⟨A,ha,Subset.rfl,hi,by simp⟩
  | @insert i L _ _ ih =>
    obtain ⟨B,hb,bs,bi,he⟩ := ih (fun j hj => hx j (Or.inr hj))
    obtain ⟨C,hc,cs,ci,ho⟩ := hr _ (hx i (mem_insert _ _)) _ hb bi
    refine ⟨C,hc,cs.trans bs,ci,?_⟩
    rintro j (rfl|hj) E hm es ei
    · exact ho E hm es ei
    · exact (he j hj E hm (es.trans cs) ei).trans (he j hj C hc cs ci).symm

theorem finite_colors (hr : RamseyDomain M) {ι : Type*} [Finite ι] (c : Set ℕ → ι)
    (ht : ∀ i, family {D ∈ reals M | c D = i} ∈ M)
    (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧
      ∀ E ∈ reals M, E ⊆ B → E.Infinite → c E = c B := by
  obtain ⟨B,hb,bs,bi,he⟩ := hr.finite_tests (finite_univ : (univ : Set ι).Finite)
    (X := fun i => {D ∈ reals M | c D = i}) (fun i _ => ht i) ha hi
  exact ⟨B,hb,bs,bi,fun E hm es ei =>
    ((he (c B) (mem_univ _) E hm es ei).mpr ⟨hb,rfl⟩).2⟩

theorem finite_colors_stem (hr : RamseyDomain M) (h : TransitiveZF M)
    {ι : Type*} [Finite ι] (c : Set ℕ → ι)
    (ht : ∀ i, family {D ∈ reals M | c D = i} ∈ M) (hs : s.Finite)
    (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ (∀ i ∈ s, ∀ j ∈ B, i < j) ∧
      ∀ E ∈ reals M, E ⊆ B → E.Infinite → c (s ∪ E) = c (s ∪ B) := by
  have sm := Two.finite_real h hs
  have st : RealTerm M (fun _ : Env 1 => s) := Term.param sm
  have ct (i : ι) : family {E ∈ reals M | c (s ∪ E) = i} ∈ M := by
    apply byRule h (fun E => c (s ∪ E) = i)
    have e := (first M 0).toReal h
    apply ((Ramp.join h st e).mem (Term.param (ht i))).congr
    intro v hv
    exact mem_family.trans (and_iff_right (union_real h sm (e.closed v hv)))
  obtain ⟨n,hn⟩ := hs.bddAbove
  obtain ⟨B,hb,bs,bi,he⟩ := hr.finite_colors (fun E => c (s ∪ E)) ct
    (diff_real h ha (Two.finite_real h (finite_Iic n))) (hi.sdiff (finite_Iic n))
  exact ⟨B,hb,bs.trans sdiff_subset,bi,
    fun _ hx _ hy => lt_of_le_of_lt (hn hx) (lt_of_not_ge (bs hy).2),he⟩

/-- A sequence of internally definable tests, uniformly in the numerical
index. All parameters are included in the defining formula. -/
def Tests (M : Set V) (P : ℕ → Set ℕ → Prop) :=
  ∀ {k : ℕ} {n : Env k → ℕ} {a : Env k → Set ℕ}, Number M n → RealTerm M a →
    Definable M (fun v => P (n v) (a v))

variable {P : ℕ → Set ℕ → Prop}

def Decided (M : Set V) (P : ℕ → Set ℕ → Prop) (n : ℕ) (B : Set ℕ) :=
  ∀ E ∈ reals M, E ⊆ B → E.Infinite → (P n E ↔ P n B)

theorem decided_def (h : TransitiveZF M) (ht : Tests M P) :
    Definable M (fun v : Env 2 => Decided M P (num (v 0)) (asReal (v 1))) := by
  unfold Decided
  apply FilterTest.forallReal h
  have b := ((first M 0).toReal h).weaken.weaken
  have n := ((first M 1).num h).lift
  have x := (first M 2).toReal h
  exact (subsetReal h x b).imp ((infinite_def h x).imp ((ht n x).iff (ht n b)))

theorem decide_all (hr : RamseyDomain M) (h : TransitiveZF M) (hc : DependentChoice M)
    (ht : Tests M P) (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ ∀ i, ∃ C ∈ reals M,
      (B \ C).Finite ∧ Decided M P i C := by
  have dense (n : ℕ) (D : Set ℕ) (hd : D ∈ reals M) (di : D.Infinite) :
      ∃ E ∈ reals M, E.Infinite ∧ (E \ D).Finite ∧ Decided M P n E := by
    have nt : Number M (fun _ : Env 1 => n) := Term.param (nat_mem_model h n)
    have hX := byRule h (P n) (ht nt ((first M 0).toReal h))
    obtain ⟨E,he,es,ei,ho⟩ := hr _ hX _ hd di
    exact ⟨E,he,ei,by rw [sdiff_eq_empty.mpr es]; exact finite_empty,
      fun F hm fs fi => (and_iff_right hm).symm.trans ((ho F hm fs fi).trans (and_iff_right he))⟩
  obtain ⟨u,hu,h0,ui,ud,ue⟩ := fusion h hc (P := Decided M P) (decided_def h ht) dense ha hi
  obtain ⟨B,hb,bi,bf⟩ := diagonal h hu ui ud
  have bai : (B ∩ A).Infinite := by
    have hf : (B \ A).Finite := h0 ▸ bf 0
    simpa using bi.sdiff hf
  refine ⟨_,inter_mem_reals h hb ha,inter_subset_right,bai,fun i => ?_⟩
  have hm : u (i+1) ∈ reals M :=
    pair_value_mem h hu ((pair_mem_omegaGraph (i := i+1)).mpr rfl)
  exact ⟨_,hm,(bf _).subset (sdiff_subset_sdiff_left inter_subset_left),ue i⟩

theorem countable_tests (hr : RamseyDomain M) (h : TransitiveZF M)
    (hc : DependentChoice M) (ht : Tests M P)
    (hcng : ∀ i, ∀ D ∈ reals M, D ⊆ A → D.Infinite →
      ∀ F ∈ reals M, F ⊆ D → (D \ F).Finite → (P i F ↔ P i D))
    (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧ ∀ i, Decided M P i B := by
  obtain ⟨B,hb,bs,bi,he⟩ := hr.decide_all h hc ht ha hi
  refine ⟨B,hb,bs,bi,fun i => ?_⟩
  obtain ⟨C,hC,bf,hd⟩ := he i
  have agree (D) (hm : D ∈ reals M) (ds : D ⊆ B) (di : D.Infinite) : P i D ↔ P i C := by
    have hf : (D \ C).Finite := bf.subset (sdiff_subset_sdiff_left ds)
    have fi : (D ∩ C).Infinite := by simpa using di.sdiff hf
    have fm := inter_mem_reals h hm hC
    have fs : (D \ (D ∩ C)).Finite := hf.subset fun _ e => ⟨e.1,fun z => e.2 ⟨e.1,z⟩⟩
    exact (hcng i _ hm (ds.trans bs) di _ fm inter_subset_left fs).symm.trans
      (hd _ fm inter_subset_right fi)
  exact fun D hm ds di => (agree D hm ds di).trans (agree B hb Subset.rfl bi).symm

/-- The color values need not be numbers. A single internal sequence
must enumerate all values taken on the cone, with repeats allowed. -/
theorem countable_colors (hr : RamseyDomain M) (h : TransitiveZF M)
    (hc : DependentChoice M) {g : V} (hg : g ∈ M) (hf : Functional g)
    {f : ℕ → V} (hm : omegaGraph f ∈ M) (c : Set ℕ → V)
    (hcoded : ∀ D ∈ reals M, D ⊆ A → D.Infinite →
      ZFSet.pair (real D) (c D) ∈ g ∧ c D ∈ range f)
    (hcng : ∀ D ∈ reals M, D ⊆ A → D.Infinite →
      ∀ F ∈ reals M, F ⊆ D → (D \ F).Finite → c F = c D)
    (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ B ∈ reals M, B ⊆ A ∧ B.Infinite ∧
      ∀ E ∈ reals M, E ⊆ B → E.Infinite → c E = c B := by
  let P (i : ℕ) (D : Set ℕ) := ZFSet.pair (real D) (f i) ∈ g
  have ht : Tests M P := fun hn hd => (Term.param hg).relation hd (Diagonal.term h hm hn) h
  have eq (i) (D) (hd : D ∈ reals M) (ds : D ⊆ A) (di : D.Infinite) :
      P i D ↔ f i = c D :=
    ⟨fun e => hf e (hcoded D hd ds di).1,fun e => by unfold P; rw [e]; exact (hcoded D hd ds di).1⟩
  have inv (i) (D) (hd : D ∈ reals M) (ds : D ⊆ A) (di : D.Infinite)
      (F) (hr' : F ∈ reals M) (fs : F ⊆ D) (ff : (D \ F).Finite) : P i F ↔ P i D := by
    have fi : F.Infinite := by
      apply (di.sdiff ff).mono
      exact fun _ e => by_contra fun hf' => e.2 ⟨e.1,hf'⟩
    rw [eq i F hr' (fs.trans ds) fi,eq i D hd ds di,hcng D hd ds di F hr' fs ff]
  obtain ⟨B,hb,bs,bi,he⟩ := hr.countable_tests h hc ht inv ha hi
  obtain ⟨i,ei⟩ := (hcoded B hb bs bi).2
  refine ⟨B,hb,bs,bi,?_⟩
  intro E hE es ei'
  have hP := (he i E hE es ei').mpr ((eq i B hb bs bi).mpr ei)
  exact ((eq i E hE (es.trans bs) ei').mp hP).symm.trans ei

end RamseyDomain

/-- Even the internally definable minimum test cannot be homogeneous
with countably many colors and no finite-change hypothesis. -/
theorem min_not_constant (h : TransitiveZF M) (ha : A ∈ reals M) (hi : A.Infinite) :
    ∃ D ∈ reals M, D ⊆ A ∧ D.Infinite ∧ sInf D ≠ sInf A := by
  let S := Iic (sInf A)
  have hi' := hi.sdiff (finite_Iic (sInf A))
  refine ⟨A \ S,diff_real h ha (Two.finite_real h (finite_Iic _)),sdiff_subset,hi',?_⟩
  exact fun e => (Nat.sInf_mem hi'.nonempty).2 (mem_Iic.mpr e.le)

end Idempotent_Ultrafilters.Universe
