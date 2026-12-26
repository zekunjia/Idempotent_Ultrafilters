module

public import Idempotent_Ultrafilters.MassReadout
public import Idempotent_Ultrafilters.MassAtlas

/-! # Finite return tests on a system of charged rows -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName Set

variable {M : Set V} {d : Space M} {A B U s t : V}

namespace Atlas

variable (L : d.Atlas) (u : d.Shift)

/-- Both comparisons are made at the same approximation index. -/
def Match (a : V) (m i : ℕ) (x : V) :=
  (x ∈ readAt (L.yes a) i ↔ x ∈ readAt (L.row a m) i) ∧
  (x ∈ u.pull (readAt (L.yes a) i) ↔ x ∈ u.pull (readAt (L.row a m) i))

theorem match_reads {a : V} (ha : a ∈ L.labels) (m : ℕ) :
    d.Reads (L.Match u a m) (fun H => L.Correct H a m ∧ L.Correct (u.iso '' H) a m) := by
  obtain ⟨y,r⟩ := L.event a ha
  apply (((Reads.atom y).iff (Reads.atom (r m))).conj
    ((Reads.atom (u.event y)).iff (Reads.atom (u.event (r m))))).congr
  · intro i x _
    simp only [Match,Shift.act,readAt_graph]
  · intro H _
    simp only [Correct,u.hit y,u.hit (r m)]

/-- A return in every positive event. The positive lower bound may
depend on the event, the finite family, and the chosen return time. -/
def Returns (X : Set ℕ) :=
  ∀ F : Finset V, (∀ a ∈ F, a ∈ L.labels) → ∀ k : ℕ, ∀ s, d.Event s → 0 < volume d.w s →
    ∃ m ≥ k, m ∈ X ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in Filter.atTop,
      δ ≤ d.w (ZFSet.sep (fun x => ∀ a ∈ F, L.Match u a m i x) (readAt s i))

def demand (X : Set ℕ) (F : Finset V) (k : ℕ) : Set d.P :=
  {p | ∃ m ≥ k, m ∈ X ∧ ∀ H, d.site.GroundGeneric H → p ∈ H →
    ∀ a ∈ F, L.Correct H a m ∧ L.Correct (u.iso '' H) a m}

variable {L u} {X : Set ℕ}

theorem Returns.dense (ret : L.Returns u X)
    {F : Finset V} (hf : ∀ a ∈ F, a ∈ L.labels) (k : ℕ) :
    Dense (L.demand u X F k) := by
  intro p
  have a := d.code_event p
  obtain ⟨m,km,mx,δ,hd,he⟩ := ret F hf k _ a (d.unpack p).pos
  obtain ⟨t,ht,et,tt⟩ := Reads.finite F (R := fun b => L.Match u b m)
    (T := fun b H => L.Correct H b m ∧ L.Correct (u.iso '' H) b m)
    (fun b hb => L.match_reads u (hf b hb) m)
  have b := a.meet ht
  have pos : 0 < volume d.w (meet (d.site.code p) t) := by
    apply hd.trans_le
    apply ge_of_tendsto (b.2.tendsto d.model d.alg d.charge)
    refine he.mono fun i hi => ?_
    have e : readAt (meet (d.site.code p) t) i =
        ZFSet.sep (fun x => ∀ a ∈ F, L.Match u a m i x) (readAt (d.site.code p) i) := by
      ext x
      rw [readAt_meet,ZFSet.mem_inter,et,ZFSet.mem_sep]
      exact and_congr_right fun hx => and_iff_right (d.alg.sub _ (a.2.2.1 i) hx)
    rwa [e]
  obtain ⟨q,eq⟩ := d.of_stream b.1 b.2 pos
  refine ⟨q,⟨m,km,mx,fun H hg hq => (tt H hg).mp ?_⟩,?_⟩
  · have e := (d.hit_code hg q).mpr hq
    rw [eq,d.hit_meet hg a ht] at e
    exact e.2
  · change Below d.w (d.site.code q) (d.site.code p)
    rw [eq]
    exact Below.meet_left d.model d.charge _ _

theorem Returns.simultaneous (ret : L.Returns u X) (hm : M.Countable) :
    ∃ H, d.site.GroundGeneric H ∧
      ∀ F : Finset V, (∀ a ∈ F, a ∈ L.labels) → ∀ k : ℕ, ∃ m ≥ k, m ∈ X ∧
        ∀ a ∈ F, L.Correct H a m ∧ L.Correct (u.iso '' H) a m := by
  let A := {F : Finset V | ∀ a ∈ F, a ∈ L.labels}
  have ca : A.Countable := by
    apply ((countable_ofPred_finite_subset hm).preimage Finset.coe_injective).mono
    exact fun F hf => ⟨F.finite_toSet,fun a ha => d.model.transitive L.inside (hf a ha)⟩
  let D := fun t : V => {q : d.P | d.site.code q ∈ t}
  let E := fun e : Finset V × ℕ => L.demand u X e.1 e.2
  have cd := (hm.mono (Set.inter_subset_left (t := {t | Dense (D t)}))).image D
  have ce := (ca.prod (Set.countable_univ (α := ℕ))).image E
  have den : ∀ T ∈ D '' (M ∩ {t | Dense (D t)}) ∪ E '' (A ×ˢ Set.univ), Dense T := by
    rintro T (⟨_,⟨_,hd⟩,rfl⟩|⟨_,⟨ha,_⟩,rfl⟩)
    · exact hd
    · exact ret.dense ha _
  obtain ⟨p⟩ := (inferInstance : Nonempty d.P)
  obtain ⟨H,hf,_,meets⟩ := exists_filter p (cd.union ce) den
  have hg : d.site.GroundGeneric H :=
    ⟨hf,fun t ht hd => meets (D t) (Or.inl ⟨t,⟨ht,hd⟩,rfl⟩)⟩
  refine ⟨H,hg,fun F ha k => ?_⟩
  obtain ⟨q,hq,m,km,mx,good⟩ :=
    meets (E (F,k)) (Or.inr ⟨(F,k),⟨ha,Set.mem_univ _⟩,rfl⟩)
  exact ⟨m,km,mx,good H hg hq⟩

/-- The marked row is toggled on precisely the requested coordinates. -/
def Toggles (L : d.Atlas) (z : V) (u : d.Shift) (A : Set ℕ) : Prop := by
  classical
  exact ∀ i, u.act (L.row z i) = if i ∈ A then diff (constant d.X) (L.row z i) else L.row z i

open scoped symmDiff in
theorem paired_of_returns (hm : M.Countable) {z : V} (mz : z ∈ L.labels)
    {w : Mixed.Family}
    (cover : ∀ X ∈ w, ∀ A ∈ reals M, ∃ u : d.Shift, L.Toggles z u A ∧ L.Returns u X) :
    L.Paired z w := by
  intro X hx A ha
  obtain ⟨u,tog,ret⟩ := cover X hx A ha
  obtain ⟨H,hg,good⟩ := ret.simultaneous hm
  refine ⟨H,_,hg,u.generic hg,?_,good⟩
  ext i
  have a := (L.event z mz).2 i
  rw [Set.mem_symmDiff]
  simp only [Set.mem_ofPred_eq,u.hit a,tog i]
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi,d.hit_compl hg a]
    tauto
  · rw [ite_eq_right hi]
    tauto

end Atlas

end Idempotent_Ultrafilters.Universe.Mass.Space
