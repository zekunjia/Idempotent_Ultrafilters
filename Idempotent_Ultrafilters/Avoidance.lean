module

public import Idempotent_Ultrafilters.PPoint
public import Idempotent_Ultrafilters.Descent
public import Idempotent_Ultrafilters.Binary
public import Idempotent_Ultrafilters.Prefix

/-! # Simultaneous avoidance for all finite number-quantifier prefixes -/

@[expose] public section

namespace Idempotent_Ultrafilters

theorem AvoidsProducts.avoidsIdempotents {U : Ultrafilter ℕ} (h : AvoidsProducts U) :
    AvoidsIdempotents U := by
  intro q hf hi r hr
  obtain ⟨V,W,f,hv,hw,hf'⟩ := binary_product hf hi
  apply h.not_arith hv hw
  have eq : Product V W = fun R => f ⁻¹' R ∈ q := funext fun R => propext (hf' R)
  rw [eq]
  exact hr.arith.reindex f

/-- No assumption about the existence of P-points is needed. -/
theorem exists_avoiding : ∃ U, Free U ∧ AvoidsProducts U ∧ AvoidsIdempotents U := by
  suffices ∃ U, Free U ∧ AvoidsProducts U by
    obtain ⟨U, hf, hp⟩ := this
    exact ⟨U, hf, hp, hp.avoidsIdempotents⟩
  by_cases h : ∃ U, PPoint U
  · obtain ⟨U, hp⟩ := h
    exact ⟨U,hp.1,hp.avoidsProducts⟩
  · exact avoidance_of_no_ppoint fun U _ hp => h ⟨U,hp⟩

/-- A single oracle works simultaneously for all ordered pairs of free factors
and all free additive idempotents. The same applies to each P-point. -/
def Simultaneous (U : Ultrafilter ℕ) : Prop :=
  (∀ V W : Ultrafilter ℕ, Free V → Free W → ¬ ArithReducible U (Product V W)) ∧
  (∀ q : Ultrafilter ℕ, Free q → Idempotent q → ¬ ArithReducible U (fun A => A ∈ q))

theorem AvoidsProducts.simultaneous {U : Ultrafilter ℕ} (h : AvoidsProducts U) :
    Simultaneous U :=
  ⟨fun _ _ => h.not_arith, fun _ => h.avoidsIdempotents.not_arith⟩

theorem simultaneous_avoidance :
    (∃ U, Free U ∧ Simultaneous U) ∧ ∀ U, PPoint U → Simultaneous U := by
  obtain ⟨U,hf,hp,_⟩ := exists_avoiding
  exact ⟨⟨U,hf,hp.simultaneous⟩,fun _ h => h.avoidsProducts.simultaneous⟩

/-- Both factors are free. Any pairing bijection codes the same product
as the image under a finite-to-one map. -/
theorem Binary.finite_to_one_product {q : Ultrafilter ℕ} (hf : Free q) (hi : Idempotent q)
    (e : ℕ ≃ ℕ × ℕ) :
    (∀ n, {m | Binary.code e m = n}.Finite) ∧
      Free (q.map Binary.low) ∧ Free (q.map Binary.high) ∧
      ∀ A : Set ℕ, A ∈ q.map (Binary.code e) ↔
        Product (q.map Binary.low) (q.map Binary.high) (e '' A) :=
  ⟨Binary.code_finite e, Binary.low_free hf hi, Binary.high_free hf hi, Binary.code_mem hf hi e⟩

end Idempotent_Ultrafilters
