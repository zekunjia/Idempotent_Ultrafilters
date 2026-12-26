module

public import Idempotent_Ultrafilters.LawCubeLimit
public import Idempotent_Ultrafilters.MassStreamOps

/-! # Clopen preimages from Boolean coordinates in an internal algebra -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Algebra

open Set MeasureTheory

variable {M : Set V} {X C : V} {ι : Type*}

theorem test_neg (alg : Algebra M X C) {P : V → Prop} (hp : ZFSet.sep P X ∈ C) :
    ZFSet.sep (fun x => ¬P x) X ∈ C := by
  have eq : ZFSet.sep (fun x => ¬P x) X = X \ ZFSet.sep P X := by
    ext x
    simp only [ZFSet.mem_sdiff,ZFSet.mem_sep]
    tauto
  rw [eq]
  exact alg.diff _ alg.univ _ hp

theorem test_any (alg : Algebra M X C) {P : ι → V → Prop}
    {I : Set ι} (hi : I.Finite) (hp : ∀ i ∈ I, ZFSet.sep (P i) X ∈ C) :
    ZFSet.sep (fun x => ∃ i ∈ I, P i x) X ∈ C := by
  induction I,hi using Set.Finite.induction_on with
  | empty =>
    have eq : ZFSet.sep (fun x => ∃ i ∈ (∅ : Set ι), P i x) X = X \ X := by
      ext x
      simp
    rw [eq]
    exact alg.diff _ alg.univ _ alg.univ
  | @insert i I _ _ ih =>
    have eq : ZFSet.sep (fun x => ∃ j ∈ insert i I, P j x) X =
        ZFSet.sep (P i) X ∪ ZFSet.sep (fun x => ∃ j ∈ I, P j x) X := by
      ext x
      simp [and_or_left]
    rw [eq]
    exact alg.join _ (hp _ (mem_insert _ _)) _ (ih fun j hj => hp j (mem_insert_of_mem _ hj))

theorem test_all (alg : Algebra M X C) [Finite ι] {P : ι → V → Prop}
    (hp : ∀ i, ZFSet.sep (P i) X ∈ C) :
    ZFSet.sep (fun x => ∀ i, P i x) X ∈ C := by
  have q := alg.test_neg (alg.test_any (P := fun i x => ¬ P i x)
    (finite_univ (α := ι)) (fun i _ => alg.test_neg (hp i)))
  simpa using q

theorem clopen (alg : Algebra M X C) (f : V → ι → Bool)
    (hf : ∀ i, ZFSet.sep (fun x => f x i = true) X ∈ C)
    (A : Set (ι → Bool)) (ha : IsClopen A) : ZFSet.sep (fun x => f x ∈ A) X ∈ C := by
  obtain ⟨J,S,_,rfl⟩ := (mem_measurableCylinders _).mp (Law.Cube.clopen_cylinder ha)
  have one (i : ι) (b : Bool) : ZFSet.sep (fun x => f x i = b) X ∈ C := by
    cases b with
    | true => exact hf i
    | false => simpa using alg.test_neg (hf i)
  have hit (x : V) : f x ∈ cylinder J S ↔ ∃ b ∈ S, ∀ i : ↥J, f x i = b i :=
    ⟨fun h => ⟨_,h,fun _ => rfl⟩,fun ⟨b,hb,e⟩ =>
      (show J.restrict (f x) ∈ S by rw [show J.restrict (f x) = b from funext e]; exact hb)⟩
  simp_rw [hit]
  exact alg.test_any (toFinite _) fun b _ => alg.test_all fun i => one i (b i)

end Idempotent_Ultrafilters.Universe.Mass.Algebra
