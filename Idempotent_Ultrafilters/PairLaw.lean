module

public import Idempotent_Ultrafilters.DenseObstruction
public import Idempotent_Ultrafilters.CompactLaw

/-!
# Paired samples and sound bits

A pair of compact cores with mass above half gives simultaneous witnesses.
The Borel realization relation is projected only after restricting to the
compact cores. The decision classes themselves need only be null measurable.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Law

open MeasureTheory Filter Set Words
open Selective (Bits supp)
open scoped symmDiff Classical

variable {Ω : Type} {R : Family} {m : Ω → Word → Bool} {G : Ω → Set ℕ → Prop}

def Favored (R : Family) (m : Ω → Word → Bool) (G : Ω → Set ℕ → Prop)
    (b : Bool) : Set Ω :=
  {s | (∃ Y, G s Y) ∧ ∀ Y, G s Y → SoundOn R (support (m s)) b Y}

def PairedWitness (m : Ω → Word → Bool) (G : Ω → Set ℕ → Prop)
    (A : Mask) (X : Set ℕ) (s t : Ω) :=
  A = support (m s) ∆ support (m t) ∧
    ∃ Y : Set ℕ, Y ⊆ X ∧ Y.Infinite ∧ G s Y ∧ G t Y

def PairRule (m : Ω → Word → Bool) (G : Ω → Set ℕ → Prop)
    (K : Bool → Set Ω) (A : Mask) (b : Bool) (Y : Set ℕ) :=
  ∃ i j : Bool, (i ^^ j) = b ∧ ∃ s ∈ K i, ∃ t ∈ K j,
    A = support (m s) ∆ support (m t) ∧ G s Y ∧ G t Y

theorem favored_disjoint (ht : Total R) (hi : ∀ s Y, G s Y → Y.Infinite) :
    Disjoint (Favored R m G false) (Favored R m G true) := by
  apply disjoint_left.mpr
  intro s hs h'
  obtain ⟨Y,hy⟩ := hs.1
  obtain ⟨T,ht',he,t,ho,_⟩ := ht.sample (hi _ _ hy) (support (m s)) ∅ ∅
  have hin : (Y ∩ T).Infinite := ht'.mono (fun _ h => ⟨he h,h⟩)
  exact Bool.false_ne_true ((hs.2 Y hy _ T ho hin).trans (h'.2 Y hy _ T ho hin).symm)

theorem pair_sound (ht : Total R) (hc : Coherent R)
    {K : Bool → Set Ω} (hk : ∀ b, K b ⊆ Favored R m G b)
    {A : Mask} {b : Bool} {Y : Set ℕ} (hg : PairRule m G K A b Y) : SoundOn R A b Y := by
  obtain ⟨i,j,rfl,s,hs,t,ht',rfl,hs',ht''⟩ := hg
  exact ((hk i hs).2 _ hs').xor ((hk j ht').2 _ ht'') ht hc

def pairBits (m : Ω → Word → Bool) (q : (Ω × Ω) × Bits) : (Word → Bool) × Bits :=
  (fun i => m q.1.1 i ^^ m q.1.2 i,q.2)

theorem support_pairBits (s t : Ω) (y : Bits) :
    support (pairBits m ((s,t),y)).1 = support (m s) ∆ support (m t) := by
  ext i
  simp only [support,pairBits,mem_symmDiff,mem_ofPred_eq]
  cases m s i <;> cases m t i <;> decide

variable [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem continuous_pairBits (hm : Continuous m) : Continuous (pairBits m) := by
  refine Continuous.prodMk (continuous_pi (fun i => ?_)) continuous_snd
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 ^^ p.2)).comp
    (((continuous_pi_iff.mp hm i).comp continuous_fst.fst).prodMk
      ((continuous_pi_iff.mp hm i).comp continuous_fst.snd))

theorem pair_analytic (hm : Continuous m)
    (hg : MeasurableSet {z : Ω × Bits | G z.1 (supp z.2)})
    {K : Bool → Set Ω} (hk : ∀ b, IsCompact (K b)) :
    AnalyticMask (fun A => PairRule m G K A true) := by
  let E := K false ×ˢ K true ∪ K true ×ˢ K false
  have he : MeasurableSet E :=
    ((hk false).measurableSet.prod (hk true).measurableSet).union
      ((hk true).measurableSet.prod (hk false).measurableSet)
  let T := {q : (Ω × Ω) × Bits |
    q.1 ∈ E ∧ G q.1.1 (supp q.2) ∧ G q.1.2 (supp q.2)}
  have hT : MeasurableSet T :=
    (he.preimage measurable_fst).inter
      ((hg.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
        (hg.preimage (measurable_fst.snd.prodMk measurable_snd)))
  apply analytic_of_range
  have eq : {z : (Word → Bool) × Bits | PairRule m G K (support z.1) true (supp z.2)} =
      pairBits m '' T := by
    ext z
    obtain ⟨a,y⟩ := z
    constructor
    · rintro ⟨i,j,he',s,hs,t,ht,ha,h1,h2⟩
      have hst : (s,t) ∈ E := by
        cases i <;> cases j
        · contradiction
        · exact Or.inl ⟨hs,ht⟩
        · exact Or.inr ⟨hs,ht⟩
        · contradiction
      refine ⟨((s,t),y),⟨hst,h1,h2⟩,Prod.ext ?_ rfl⟩
      have hh := (support_pairBits (m := m) s t y).trans ha.symm
      simpa only [bits_support] using congrArg bits hh
    · rintro ⟨⟨⟨s,t⟩,y⟩,⟨h,h1,h2⟩,e⟩
      rw [← e]
      rcases h with h|h
      · exact ⟨false,true,rfl,s,h.1,t,h.2,support_pairBits s t y,h1,h2⟩
      · exact ⟨true,false,rfl,s,h.1,t,h.2,support_pairBits s t y,h1,h2⟩
  rw [eq]
  have : PolishSpace ((Ω × Ω) × Bits) := by
    constructor
  exact hT.analyticSet.image_of_continuous (continuous_pairBits hm)

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {D : Set ℕ} {r : Bases.OrderRel}

omit [IsProbabilityMeasure ν] in
theorem half_bound (ho : Bases.Short r) (hi : D.Infinite)
    (ht : Total R) (hc : Coherent R) (hm : Continuous m)
    (hg : MeasurableSet {z : Ω × Bits | G z.1 (supp z.2)})
    (hp : ∀ A X, X ⊆ D → X.Infinite → Coupled ν (PairedWitness m G A X))
    {K : Bool → Set Ω} (hk : ∀ b, IsCompact (K b) ∧ K b ⊆ Favored R m G b) :
    ν.real (K false ∪ K true) ≤ 1 / 2 := by
  apply compact_half (fun b => (hk b).1) hp
  intro h
  apply dense_obstruction ho hi ht hc
    (Γ := PairRule m G K) (fun _ _ _ => pair_sound ht hc (fun b => (hk b).2)) _
    (pair_analytic hm hg (fun b => (hk b).1))
  intro A X hX hx
  obtain ⟨s,hs,t,ht',e,Y,hy,hyi,h1,h2⟩ := h A X hX hx
  have aux (a : Ω) (ha : a ∈ K false ∪ K true) : ∃ b, a ∈ K b :=
    ha.elim (fun h' => ⟨false,h'⟩) fun h' => ⟨true,h'⟩
  obtain ⟨i,hsi⟩ := aux s hs
  obtain ⟨j,htj⟩ := aux t ht'
  exact ⟨Y,hy,hyi,_,i,j,rfl,s,hsi,t,htj,e,h1,h2⟩

theorem excluded (ho : Bases.Short r) (hi : D.Infinite)
    (ht : Total R) (hc : Coherent R) (hm : Continuous m)
    (hg : MeasurableSet {z : Ω × Bits | G z.1 (supp z.2)})
    (hin : ∀ s Y, G s Y → Y.Infinite)
    (hp : ∀ A X, X ⊆ D → X.Infinite → Coupled ν (PairedWitness m G A X))
    (hn : ∀ b, NullMeasurableSet (Favored R m G b) ν) :
    ¬ ∀ᵐ s ∂ν, s ∈ Favored R m G false ∪ Favored R m G true :=
  not_conull hn (favored_disjoint ht hin) (fun _ hk => half_bound ho hi ht hc hm hg hp hk)

end Idempotent_Ultrafilters.Law
