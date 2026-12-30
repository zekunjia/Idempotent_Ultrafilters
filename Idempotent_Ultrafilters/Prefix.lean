module

public import Idempotent_Ultrafilters.Reduction
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Fixed number prefixes over continuous queries

Quantifiers in a prefix are independent of the input and of the preceding
answers. A uniform bound on the depth of a tree of countable unions and
intersections is sufficient to convert that tree into one alternating prefix.
-/

@[expose] public section

open Topology

namespace Idempotent_Ultrafilters

/-- Characteristic functions have value true at members of the set. -/
def support {I : Type} (x : I → Bool) : Set I := {i | x i = true}

open scoped Classical in
noncomputable def bits {I : Type} (A : Set I) : I → Bool := fun i => decide (i ∈ A)

@[simp] theorem bits_true {I : Type} (A : Set I) (i : I) :
    bits A i = true ↔ i ∈ A := by simp [bits]

@[simp] theorem support_bits {I : Type} (A : Set I) : support (bits A) = A :=
  Set.ext (bits_true A)

@[simp] theorem bits_support {I : Type} (x : I → Bool) : bits (support x) = x :=
  funext fun i => Bool.eq_iff_iff.mpr (bits_true (support x) i)

/-- Compactness makes the read bound of one continuous bit independent of the input. -/
theorem continuous_bit_bound {f : (ℕ → Bool) → Bool} (hf : Continuous f) :
    ∃ k : ℕ, ∀ x y : ℕ → Bool, (∀ i < k, x i = y i) → f x = f y := by
  have local_bound (x : ℕ → Bool) :
      ∃ k, ∀ y ∈ PiNat.cylinder x k, f y = f x := by
    have ho : IsOpen (f ⁻¹' {f x}) := (isOpen_discrete _).preimage hf
    obtain ⟨_, ⟨y, k, rfl⟩, hx, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
        (show x ∈ f ⁻¹' {f x} from rfl) ho
    rw [← PiNat.mem_cylinder_iff_eq.mp hx] at hsub
    exact ⟨k, fun _ hz => hsub hz⟩
  choose L hL using local_bound
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover
    (fun x => PiNat.cylinder x (L x))
    (fun x => (PiNat.isOpen_cylinder (fun _ => Bool) x _).mem_nhds
      (PiNat.self_mem_cylinder _ _))
  refine ⟨s.sup L, ?_⟩
  intro x y hxy
  have hx : x ∈ ⋃ z ∈ s, PiNat.cylinder z (L z) := by rw [hs]; trivial
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
  have hyz : y ∈ PiNat.cylinder z (L z) := by
    refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
    exact (hxy i (lt_of_lt_of_le hi (Finset.le_sup hz))).symm.trans
      (PiNat.mem_cylinder_iff.mp hxz i hi)
  exact (hL z x hxz).trans (hL z y hyz).symm

theorem reads_of_continuous {f : (ℕ → Bool) → ℕ → Bool} (hf : Continuous f) :
    Reads (fun A => support (f (bits A))) := by
  intro n
  obtain ⟨k, hk⟩ := continuous_bit_bound (continuous_pi_iff.mp hf n)
  refine ⟨k, fun A B h => Bool.eq_iff_iff.mp (hk _ _ ?_)⟩
  intro i hi
  exact Bool.eq_iff_iff.mpr ((bits_true A i).trans ((h i hi).trans (bits_true B i).symm))

theorem Reads.continuous {F : Set ℕ → Set ℕ} (h : Reads F) :
    Continuous (fun x => bits (F (support x))) := by
  apply continuous_pi
  intro n
  obtain ⟨k, hk⟩ := h n
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ContinuousAt.congr_of_eventuallyEq
    (continuousAt_const (y := bits (F (support x)) n))
  have hmem := (PiNat.isOpen_cylinder (fun _ => Bool) x k).mem_nhds
    (PiNat.self_mem_cylinder x k)
  apply Filter.mem_of_superset hmem
  intro y hy
  apply Bool.eq_iff_iff.mpr
  rw [bits_true, bits_true]
  exact hk _ _ fun i hi => Bool.eq_iff_iff.mp (PiNat.mem_cylinder_iff.mp hy i hi)

/-- Read a finite prefix from the left. True means universal, false existential.
The argument list supplied to the predicate is in the same order. -/
def QEval : List Bool → (List ℕ → Prop) → Prop
  | [], P => P []
  | true :: qs, P => ∀ i, QEval qs (fun v => P (i :: v))
  | false :: qs, P => ∃ i, QEval qs (fun v => P (i :: v))

theorem QEval.congr (qs : List Bool) {P Q : List ℕ → Prop}
    (h : ∀ v, P v ↔ Q v) : QEval qs P ↔ QEval qs Q := by
  rw [funext (fun v => propext (h v))]

/-- One finite prefix and an array of continuous functions work on all inputs.
In particular, indices range over numbers, never sets or ultrafilters. -/
def ArithReducible {I : Type} (U : Ultrafilter ℕ) (D : Set I → Prop) : Prop :=
  ∃ (qs : List Bool) (F : List ℕ → (I → Bool) → ℕ → Bool),
    (∀ v, Continuous (F v)) ∧
    ∀ x, D (support x) ↔ QEval qs (fun v => support (F v x) ∈ U)

/-- Pulling back along any coordinate map preserves the specified prefix,
including the empty prefix. No injectivity or surjectivity is needed. -/
theorem reindex_same_prefix {I J : Type} {U : Ultrafilter ℕ} {D : Set I → Prop}
    {qs : List Bool}
    (h : ∃ F : List ℕ → (I → Bool) → ℕ → Bool, (∀ v, Continuous (F v)) ∧
      ∀ x, D (support x) ↔ QEval qs (fun v => support (F v x) ∈ U)) (f : I → J) :
    ∃ F : List ℕ → (J → Bool) → ℕ → Bool, (∀ v, Continuous (F v)) ∧
      ∀ x, D (f ⁻¹' support x) ↔ QEval qs (fun v => support (F v x) ∈ U) := by
  obtain ⟨F, hf, he⟩ := h
  refine ⟨fun v x => F v (x ∘ f), ?_, fun x => he (x ∘ f)⟩
  exact fun v => (hf v).comp (continuous_pi fun i => continuous_apply (f i))

theorem ArithReducible.reindex {I J : Type} {U : Ultrafilter ℕ} {D : Set I → Prop}
    (h : ArithReducible U D) (f : I → J) :
    ArithReducible U (fun A => D (f ⁻¹' A)) := by
  obtain ⟨qs, hqs⟩ := h
  exact ⟨qs, reindex_same_prefix hqs f⟩

theorem qEval_red (U : Ultrafilter ℕ) (qs : List Bool)
    (F : List ℕ → Set ℕ → Set ℕ) (h : ∀ v, Reads (F v)) :
    Red U qs.length (fun x => QEval qs (fun v => F v x ∈ U)) := by
  induction qs generalizing F with
  | nil => exact .query (F []) (h [])
  | cons b qs ih =>
    cases b
    · exact .sup (fun i x => QEval qs (fun v => F (i :: v) x ∈ U))
        (fun i => ih (fun v => F (i :: v)) (fun v => h (i :: v)))
    · exact .inf (fun i x => QEval qs (fun v => F (i :: v) x ∈ U))
        (fun i => ih (fun v => F (i :: v)) (fun v => h (i :: v)))

theorem ArithReducible.red {U : Ultrafilter ℕ} {D : Set ℕ → Prop}
    (h : ArithReducible U D) : ∃ r, Red U r D := by
  obtain ⟨qs, F, hf, he⟩ := h
  refine ⟨qs.length, ?_⟩
  have hD : D = fun A => QEval qs (fun v => support (F v (bits A)) ∈ U) := by
    funext A
    exact propext (by simpa only [support_bits] using he (bits A))
  rw [hD]
  exact qEval_red U qs _ fun v => reads_of_continuous (hf v)

/-- Pad each level by an opposite dummy quantifier so that the prefix
is independent of all choices of union versus intersection at that depth. -/
def pairedPrefix : ℕ → List Bool
  | 0 => []
  | r+1 => true :: false :: pairedPrefix r

@[simp] theorem pairedPrefix_length (r : ℕ) : (pairedPrefix r).length = 2*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [pairedPrefix, ih, Nat.mul_succ]

theorem Red.uniform {U : Ultrafilter ℕ} {D : Set ℕ → Prop} {r : ℕ}
    (h : Red U r D) :
    ∃ F : List ℕ → Set ℕ → Set ℕ, (∀ v, Reads (F v)) ∧
      ∀ x, D x ↔ QEval (pairedPrefix r) (fun v => F v x ∈ U) := by
  induction h with
  | query F hf => exact ⟨fun _ => F, fun _ => hf, fun _ => Iff.rfl⟩
  | @sup r D _ ih =>
    choose F hf he using ih
    refine ⟨fun v => F (v.tail.headD 0) v.tail.tail, fun _ => hf _ _, ?_⟩
    intro x
    change (∃ i, D i x) ↔ ∀ _ : ℕ, ∃ i : ℕ,
      QEval (pairedPrefix r) (fun v => F i v x ∈ U)
    exact ⟨fun ⟨i, hi⟩ _ => ⟨i, (he i x).mp hi⟩, fun H => (exists_congr (he · x)).mpr (H 0)⟩
  | @inf r D _ ih =>
    choose F hf he using ih
    refine ⟨fun v => F (v.headD 0) v.tail.tail, fun _ => hf _ _, ?_⟩
    intro x
    change (∀ i, D i x) ↔ ∀ i : ℕ, ∃ _ : ℕ,
      QEval (pairedPrefix r) (fun v => F i v x ∈ U)
    exact ⟨fun H i => ⟨0, (he i x).mp (H i)⟩, fun H i =>
      (he i x).mpr (by obtain ⟨_, hi⟩ := H i; exact hi)⟩

theorem Red.arith {U : Ultrafilter ℕ} {D : Set ℕ → Prop} {r : ℕ}
    (h : Red U r D) : ArithReducible U D := by
  obtain ⟨F, hf, he⟩ := h.uniform
  refine ⟨pairedPrefix r, fun v x => bits (F v (support x)), fun v => (hf v).continuous, ?_⟩
  intro x
  simpa only [support_bits] using he (support x)

theorem arith_iff_red {U : Ultrafilter ℕ} {D : Set ℕ → Prop} :
    ArithReducible U D ↔ ∃ r, Red U r D :=
  ⟨ArithReducible.red, fun ⟨_, h⟩ => h.arith⟩

/-- Coding a relation by a single subset of the natural numbers does not alter
the class of available reductions. -/
theorem product_iff_red {U V W : Ultrafilter ℕ} :
    ArithReducible U (Product V W) ↔ ∃ r, Red U r (fun x => x ∈ tensor V W) := by
  rw [← arith_iff_red]
  constructor
  · intro h
    exact h.reindex (fun p => Nat.pair p.1 p.2)
  · intro h
    have he : Product V W = (fun R => Nat.unpair ⁻¹' R ∈ tensor V W) :=
      funext fun R => propext (tensor_mem V W R)
    rw [he]
    exact h.reindex Nat.unpair

theorem AvoidsProducts.not_arith {U V W : Ultrafilter ℕ} (h : AvoidsProducts U)
    (hv : Free V) (hw : Free W) : ¬ ArithReducible U (Product V W) := by
  intro hr
  obtain ⟨r, hred⟩ := product_iff_red.mp hr
  exact h V W hv hw r hred

theorem AvoidsIdempotents.not_arith {U q : Ultrafilter ℕ} (h : AvoidsIdempotents U)
    (hf : Free q) (hi : Idempotent q) : ¬ ArithReducible U (fun x => x ∈ q) := by
  intro hr
  obtain ⟨r, hred⟩ := hr.red
  exact h q hf hi r hred

/-- The literal universal-existential case, allowing a separate continuous map
for each pair of number indices. -/
theorem AvoidsIdempotents.not_pi_two {U q : Ultrafilter ℕ} (h : AvoidsIdempotents U)
    (hf : Free q) (hi : Idempotent q)
    (F : ℕ → ℕ → (ℕ → Bool) → ℕ → Bool) (hc : ∀ i j, Continuous (F i j)) :
    ¬ ∀ x, support x ∈ q ↔ ∀ i, ∃ j, support (F i j x) ∈ U := by
  intro he
  apply h.not_arith hf hi
  exact ⟨[true, false], fun v => F (v.headD 0) (v.tail.headD 0), fun _ => hc _ _, he⟩

end Idempotent_Ultrafilters
