module

public import Idempotent_Ultrafilters.InternalIdealRun

/-! # Uniform coding and bounds for the six fields of an array record -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Words Binary

variable {M : Set V} {I : Instance}

noncomputable def panelField (a b c d e f : V) : ℕ → V
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

noncomputable def bundle (a b c d e f : V) := omegaGraph (panelField a b c d e f)

theorem bundle_term (h : TransitiveZF M) {k : ℕ} {a b c d e f : Env k → V}
    (ma : Term M a) (mb : Term M b) (mc : Term M c)
    (md : Term M d) (me : Term M e) (mf : Term M f) :
    Term M fun v => bundle (a v) (b v) (c v) (d v) (e v) (f v) := by
  unfold bundle
  apply Term.graph_by h
  apply Term.of_graph
  · intro v hv
    have t : ∀ j, drop v j ∈ M := fun j => hv j.succ
    generalize num (v 0) = i
    match i with
    | 0 => exact ma.closed _ t
    | 1 => exact mb.closed _ t
    | 2 => exact mc.closed _ t
    | 3 => exact md.closed _ t
    | 4 => exact me.closed _ t
    | _+5 => exact mf.closed _ t
  · let y := first M (k+1)
    have i := ((first M k).num h).lift
    have n (j : ℕ) := eqNat i (b := fun _ => j) (Term.param (nat_mem_model h _))
    have row (j : ℕ) {x : Env k → V} (m : Term M x) :=
      (n j).and (y.eq m.weaken.weaken)
    have bound := Diagonal.le (a := fun _ => 5) (Term.param (nat_mem_model h _)) i
    apply ((row 0 ma).or ((row 1 mb).or ((row 2 mc).or ((row 3 md).or
      ((row 4 me).or (bound.and (y.eq mf.weaken.weaken))))))).congr
    intro v _
    change _ ↔ v 0 = panelField (a (drop (drop v))) (b (drop (drop v))) (c (drop (drop v)))
      (d (drop (drop v))) (e (drop (drop v))) (f (drop (drop v))) (num (drop v 0))
    generalize num (drop v 0) = j
    match j with
    | 0 | 1 | 2 | 3 | 4 | _+5 => simp [panelField]

theorem bundle_eq (S : Solution I) : record S =
    bundle (real (range S.y)) (omegaGraph fun i => real (numbers (I.test i)))
      (real {i | S.bit i = true}) (real I.X) (omegaGraph fun i => nat (S.y i))
      (omegaGraph fun i => omegaGraph fun j => nat (encode (S.w i j))) := by
  rfl

theorem record_in (h : TransitiveZF M) (S : Solution I)
    (mf : omegaGraph (fun i => real (numbers (I.test i))) ∈ M)
    (mb : {i | S.bit i = true} ∈ reals M) (mx : I.X ∈ reals M)
    (my : MapCode M S.y)
    (mw : omegaGraph (fun i => omegaGraph fun j => nat (encode (S.w i j))) ∈ M) :
    record S ∈ M := by
  rw [bundle_eq]
  exact (bundle_term h (Term.param (n := 0) (ranged h my)) (Term.param mf)
    (Term.param mb) (Term.param mx) (Term.param my) (Term.param mw)).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem record_at (h : TransitiveZF M) {S : Solution I} (m : record S ∈ M) (i : ℕ) :
    fields S i ∈ M :=
  pair_value_mem h m ((pair_mem_omegaGraph (i := i)).mpr rfl)

private theorem graph_bound (h : TransitiveZF M) {A : V} (ma : A ∈ M) :
    ∃ P ∈ M, ∀ g : ℕ → V, omegaGraph g ∈ M → (∀ n, g n ∈ A) → omegaGraph g ∈ P := by
  obtain ⟨Z,mz,ez⟩ := Fusion.bound h h.infinity ma
  obtain ⟨P,mp,ep⟩ := h.power _ mz
  refine ⟨P,mp,fun g mg e => (ep _).mpr ⟨mg,?_⟩⟩
  intro z hz
  obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
  exact ez _ (nat_mem_omega i) _ (e i)

theorem record_bound (h : TransitiveZF M) :
    ∃ P ∈ M, ∀ I, ∀ S : Solution I, record S ∈ M → record S ∈ P := by
  obtain ⟨N,mn,en⟩ := graph_bound h h.infinity
  obtain ⟨F,mf,ef⟩ := graph_bound h (reals_mem h)
  obtain ⟨W,mw,ew⟩ := graph_bound h mn
  have un {x y : V} (mx : x ∈ M) (my : y ∈ M) : x ∪ y ∈ M := by
    simpa only [ZFSet.sUnion_pair] using h.unions _ (h.pairing _ mx _ my)
  obtain ⟨P,mp,ep⟩ := graph_bound h (un (reals_mem h) (un mn (un mf mw)))
  refine ⟨P,mp,fun I S m => ep _ m fun i => ?_⟩
  have mi := record_at h m i
  simp only [ZFSet.mem_union]
  match i with
  | 0 => exact .inl (mem_family.mpr mi)
  | 1 =>
    refine .inr (.inr (.inl (ef _ mi ?_)))
    exact fun j => mem_family.mpr (pair_value_mem h mi ((pair_mem_omegaGraph (i := j)).mpr rfl))
  | 2 => exact .inl (mem_family.mpr mi)
  | 3 => exact .inl (mem_family.mpr mi)
  | 4 => exact .inr (.inl (en _ mi (fun _ => nat_mem_omega _)))
  | _+5 =>
    refine .inr (.inr (.inr (ew _ mi ?_)))
    exact fun j => en _ (pair_value_mem h mi ((pair_mem_omegaGraph (i := j)).mpr rfl))
      (fun _ => nat_mem_omega _)

end Idempotent_Ultrafilters.Universe.Arrays
