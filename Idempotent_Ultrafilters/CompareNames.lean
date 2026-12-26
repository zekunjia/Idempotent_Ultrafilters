module

public import Idempotent_Ultrafilters.Profile
public import Idempotent_Ultrafilters.PairLaw

/-! # Comparing decisions by synchronized countable approximations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open Filter Set Words
open scoped Classical

def testSet (F : Tests) (s : Sample) (i : ℕ) := {k | F i s k = true}

def Approximates (F : Tests) (s : Sample) (X : Set ℕ) :=
  X.Infinite ∧ ∀ i, s.2 i = true → (X \ testSet F s i).Finite

variable {F : Tests} {s : Sample} {X Y : Set ℕ}

theorem Realizes.approximates (h : Realizes F s X) : Approximates F s X := by
  refine ⟨h.1,fun i hi => ?_⟩
  obtain ⟨k,hk⟩ := h.2 i
  apply (finite_Iio k).subset
  rintro m ⟨hm,hn⟩
  exact lt_of_not_ge fun h' => hn ((hk m hm h').trans hi)

theorem Realizes.answer (h : Realizes F s X) (i : ℕ) :
    s.2 i = true ↔ (X \ testSet F s i).Finite := by
  refine ⟨h.approximates.2 i,?_⟩
  intro hf
  obtain ⟨k,hk⟩ := h.2 i
  obtain ⟨m,hm,hgt⟩ := (h.1.sdiff hf).exists_gt k
  exact (hk m hm.1 hgt.le).symm.trans
    (show m ∈ testSet F s i from by_contra fun hn => hm.2 ⟨hm.1,hn⟩)

theorem Realizes.read (h : Realizes F s X) (Y : Set ℕ) (hy : Y ∈ range (testSet F s)) :
    (∃ i, testSet F s i = Y ∧ s.2 i = true) ↔ (X \ Y).Finite := by
  obtain ⟨j,rfl⟩ := hy
  constructor
  · rintro ⟨i,he,hi⟩
    rw [← he]
    exact (h.answer i).mp hi
  · exact fun he => ⟨j,rfl,(h.answer j).mpr he⟩

theorem Realizes.intersects (h : Realizes F s X) (k : Realizes F s Y)
    {A B : Set ℕ} (ha : X ⊆ A) (hb : Y ⊆ B) (e : A ∈ range (testSet F s)) : (A ∩ B).Infinite := by
  have h₁ := (k.read A e).mp ((h.read A e).mpr (by simp [sdiff_eq_empty.mpr ha]))
  apply (k.1.sdiff h₁).mono
  rintro n ⟨hn,ha'⟩
  exact ⟨by_contra fun he => ha' ⟨hn,he⟩,hb hn⟩

/-- A reading of a name on a sequence of dense requirements. Only chains
meeting the requirements have to give an actual occurrence. -/
structure Reading (R : Family) (F : Tests) (s : Sample) (b : Bool) where
  P : Type
  root : P
  refines : P → P → Prop
  refl : ∀ x, refines x x
  trans : ∀ {x y z}, refines x y → refines y z → refines x z
  req : ℕ → Set P
  dense : ∀ n p, ∃ q, refines q p ∧ q ∈ req n
  read : P → Set ℕ
  persist : ∀ p q, refines q p → read p ⊆ read q
  coded : ∀ p, {k | ∃ q, refines q p ∧ k ∈ read q} ∈ range (testSet F s)
  valid : ∀ c : ℕ → P, (∀ n, refines (c (n+1)) (c n)) →
    (∀ n, ∃ j, c j ∈ req n) →
    ∃ Y, Occurs R (support s.1) b Y ∧ (⋃ n, read (c n)) ⊆ Y ∧
      Realizes F s (⋃ n, read (c n))

variable {R : Family} {b : Bool}

def Reading.poss (a : Reading R F s b) (p : a.P) :=
  {k | ∃ q, a.refines q p ∧ k ∈ a.read q}

theorem Reading.possible (a : Reading R F s b) (p : a.P) :
    ∃ X ⊆ a.poss p, Realizes F s X := by
  choose step hr hd using a.dense
  let c : ℕ → a.P := Nat.rec p step
  have hc (n) : a.refines (c n) p := by
    induction n with
    | zero => exact a.refl _
    | succ n ih => exact a.trans (hr n (c n)) ih
  obtain ⟨_,_,_,he⟩ := a.valid c (fun i => hr i (c i)) (fun i => ⟨i+1,hd i (c i)⟩)
  refine ⟨_,?_,he⟩
  intro m hm
  obtain ⟨n,hn⟩ := mem_iUnion.mp hm
  exact ⟨c n,hc n,hn⟩

theorem Reading.synchronize {b' : Bool} (a : Reading R F s b) (d : Reading R F s b')
    (hc : Coherent R) : b = b' := by
  have meet (n : ℕ) (p : a.P × d.P) :
      ∃ q : a.P × d.P, a.refines q.1 p.1 ∧ d.refines q.2 p.2 ∧
        q.1 ∈ a.req n ∧ q.2 ∈ d.req n ∧ ∃ k > n, k ∈ a.read q.1 ∧ k ∈ d.read q.2 := by
    obtain ⟨X,hx,h₁⟩ := a.possible p.1
    obtain ⟨Y,hy,h₂⟩ := d.possible p.2
    obtain ⟨k,⟨⟨u,hu,hm⟩,⟨w,hw,hn⟩⟩,hk⟩ :=
      (h₁.intersects h₂ hx hy (a.coded _)).exists_gt n
    obtain ⟨u',h',he⟩ := a.dense n u
    obtain ⟨w',h'',he'⟩ := d.dense n w
    exact ⟨(u',w'),a.trans h' hu,d.trans h'' hw,he,he',k,hk,
      a.persist _ _ h' hm,d.persist _ _ h'' hn⟩
  choose step hstep using meet
  let c : ℕ → a.P × d.P := Nat.rec (a.root,d.root) step
  obtain ⟨Y,hy,hY,_⟩ := a.valid (fun i => (c i).1)
    (fun i => (hstep i (c i)).1) (fun i => ⟨i+1,(hstep i (c i)).2.2.1⟩)
  obtain ⟨Z,hz,hZ,_⟩ := d.valid (fun i => (c i).2)
    (fun i => (hstep i (c i)).2.1) (fun i => ⟨i+1,(hstep i (c i)).2.2.2.1⟩)
  apply hc.compatible hy hz
  intro hfin
  obtain ⟨n,hn⟩ := hfin.bddAbove
  obtain ⟨k,hk,ha,hd⟩ := (hstep n (c n)).2.2.2.2
  exact hk.not_ge (hn ⟨hY (mem_iUnion.mpr ⟨n+1,ha⟩),hZ (mem_iUnion.mpr ⟨n+1,hd⟩)⟩)

/-- An overlapping occurrence admits a countable name with coded possibilities. -/
def Readable (R : Family) (F : Tests) (s : Sample) :=
  ∀ b Y Z, Occurs R (support s.1) b Y → Realizes F s Z → (Z ∩ Y).Infinite →
    Nonempty (Reading R F s b)

theorem Readable.common_bit (h : Readable R F s) (ht : Total R) (hc : Coherent R)
    (hx : Realizes F s X) : ∃ b, s ∈ Favored R Prod.fst (Realizes F) b := by
  obtain ⟨Y,hy,hY,t,ho,_⟩ := ht.sample hx.1 (support s.1) ∅ ∅
  have hu : (X ∩ Y).Infinite := hy.mono (fun _ hn => ⟨hY hn,hn⟩)
  obtain ⟨a⟩ := h _ _ _ ho hx hu
  refine ⟨decide (t ∈ support s.1),⟨X,hx⟩,fun Z hz b W hw hi => ?_⟩
  obtain ⟨d⟩ := h b W Z hw hz hi
  exact a.synchronize d hc

def Paired (F : Tests) (A : Mask) (X : Set ℕ) (s t : Sample) :=
  A = symmDiff (support s.1) (support t.1) ∧ JointFinite F X s t

open MeasureTheory

variable {ν : Measure Sample}

theorem coupled_joint (A : Mask) (X : Set ℕ) (hp : Coupled ν (Paired F A X)) :
    Coupled ν (PairedWitness Prod.fst (Realizes F) A X) := by
  obtain ⟨π,hπ,hl,hr,he⟩ := hp
  refine ⟨π,hπ,hl,hr,he.mono ?_⟩
  rintro ⟨s,t⟩ ⟨e,hg⟩
  obtain ⟨Y,hy,hs,ht⟩ := simultaneous_iff.mpr hg
  exact ⟨e,Y,hy,hs.1,hs,ht⟩

theorem ae_favored [IsProbabilityMeasure ν] (ht : Total R) (hc : Coherent R)
    (hn : ∀ᵐ s ∂ν, Readable R F s) {D : Set ℕ}
    (hp : Coupled ν (Paired F ∅ D)) :
    ∀ᵐ s ∂ν, s ∈ Favored R Prod.fst (Realizes F) false ∪ Favored R Prod.fst (Realizes F) true := by
  let _ : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric Sample
  filter_upwards [hn,(coupled_joint _ _ hp).ae_witness] with s hs he
  obtain ⟨_,_,Y,_,_,hy,_⟩ := he
  obtain ⟨b,hb⟩ := hs.common_bit ht hc hy
  cases b
  · exact .inl hb
  · exact .inr hb

end Idempotent_Ultrafilters.Law
