module

public import Idempotent_Ultrafilters.LawSuccessor

/-!
# Preservation of recurrence by an invariant successor law

The old equations are Borel events transported among themselves by the
action. Almost sure recurrence for each finite list suffices: one
intersection of filter members, one common bound, and one finite list of
translated equations handle an arbitrary finite set of demands.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace Idempotent_Ultrafilters.Law

variable {X G E γ : Type*} [MeasurableSpace X]

/-- A reservoir, a strict lower bound for the witness, and two finite
lists: old equations and new coordinates. -/
structure Request (v : Filter ℕ) (E G : Type*) where
  reservoir : Set ℕ
  large : reservoir ∈ v
  bound : ℕ
  old : Finset E
  fresh : Finset G

def Recurs (ν : ProbabilityMeasure X) (v : Filter ℕ) (P : E → ℕ → Set X) : Prop :=
  ∀ H ∈ v, ∀ A : Finset E, ∀ᵐ x ∂(ν : Measure X),
    ∀ b : ℕ, ∃ n ∈ H, b < n ∧ ∀ e ∈ A, x ∈ P e n

variable {ν : ProbabilityMeasure X} {v : Filter ℕ} {P : E → ℕ → Set X}

def Request.demand (hp : ∀ e n, MeasurableSet (P e n)) (d : Request v E G) :
    Demand X G where
  allowed := fun n => {x | n ∈ d.reservoir ∧ d.bound < n ∧ ∀ e ∈ d.old, x ∈ P e n}
  borel := by
    intro n
    have e : {x | n ∈ d.reservoir ∧ d.bound < n ∧ ∀ e ∈ d.old, x ∈ P e n} =
        {x : X | n ∈ d.reservoir ∧ d.bound < n} ∩ ⋂ e ∈ d.old, P e n := by
      ext; simp [and_assoc]
    rw [e]
    exact (MeasurableSet.const _).inter
      (MeasurableSet.biInter d.old.countable_toSet fun i _ => hp i n)
  coords := d.fresh

theorem recurrent_of_recurs {T : γ → X → X} {ρ : γ → E → E}
    (hp : ∀ e n, MeasurableSet (P e n)) (hr : Recurs ν v P)
    (ht : ∀ a e n x, T a x ∈ P e n ↔ x ∈ P (ρ a e) n) :
    Recurrent ν T (Request.demand (v := v) (G := G) hp) := by
  classical
  intro J F
  let H := ⋂ d : ↥J, d.val.reservoir
  have hH : H ∈ v := Filter.iInter_mem.mpr fun d => d.val.large
  let b := J.sup Request.bound
  let A := J.biUnion fun d => F.biUnion fun a => d.old.image (ρ a)
  filter_upwards [hr H hH A] with x hx
  obtain ⟨n,hn,hb,hx⟩ := hx b
  refine ⟨n, fun d hd a ha => ⟨mem_iInter.mp hn ⟨d,hd⟩, ?_, ?_⟩⟩
  · exact lt_of_le_of_lt (Finset.le_sup (f := Request.bound) hd) hb
  · intro e he
    exact (ht a e n x).mpr (hx _ (Finset.mem_biUnion.mpr
      ⟨d,hd,Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image_of_mem _ he⟩⟩))

/-- An invariant extension with the full recurrence conclusion for every
finite list of old and new equations, separately on every filter member. -/
theorem recurrent_successor [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] [BorelSpace X] [Countable G] [AddCommGroup γ]
    {T : γ → X → X} {ρ : γ → E → E} {σ : γ → G → G} {θ : G → ℕ → X → Bool}
    (h₂ : ∀ a : γ, a + a = 0)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (ht : ∀ a, Continuous (T a)) (hv : ∀ a, ν.map (T a) = ν)
    (hp : ∀ e n, MeasurableSet (P e n)) (hr : Recurs ν v P)
    (hP : ∀ a e n x, T a x ∈ P e n ↔ x ∈ P (ρ a e) n)
    (hm : ∀ g n, Measurable (θ g n))
    (he : ∀ a g n x, θ g n (T a x) = θ (σ a g) n x) :
    ∃ π : Joint X (G → Bool), Extends ν π ∧
      (∀ a, π.map (act T σ a) = π) ∧
      (∀ H ∈ v, ∀ (A : Finset E) (B : Finset G),
        ∀ᵐ z ∂(π : Measure (X × (G → Bool))),
          ∀ b : ℕ, ∃ n ∈ H, b < n ∧ (∀ e ∈ A, z.1 ∈ P e n) ∧
            ∀ g ∈ B, θ g n z.1 = z.2 g) := by
  obtain ⟨π,hπ,hs,hi⟩ := successor h₂ h0 hadd ht hv hm he
    (recurrent_of_recurs hp hr hP)
  refine ⟨π,hπ,hi,fun H hH A B => ae_all_iff.mpr fun b => ?_⟩
  filter_upwards [hs ⟨H,hH,b,A,B⟩] with z hz
  obtain ⟨n,⟨hn,hb,hA⟩,hB⟩ := hz
  exact ⟨n,hn,hb,hA,fun g hg => hB ⟨g,hg⟩⟩

end Idempotent_Ultrafilters.Law
