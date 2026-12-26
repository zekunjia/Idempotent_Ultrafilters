module

public import Idempotent_Ultrafilters.NumericalOpposite

/-!
# Four laws of the family of zero sets

Only membership, not the particular nonzero rejection value of a
functional, is visible in these laws. They are equivalent to the three
tests used in the arithmetic obstruction, even over nonstandard numbers.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool} {C : Frame indexed} {u : C.Functional}

/-- One matrix for arbitrary representatives of the number sort. The
three real arguments need not be binary or distinct. -/
def FilterMatrix (C : Frame indexed) (u : C.Functional)
    (x y z : C.Real) {ι : Type} (v : ι → C.Num) : Prop :=
  let Z := fun a i => C.read a (v i) = C.zero
  let P := fun a => C.answer u a = C.zero
  let gt := fun i k => C.binary Primrec.nat_sub (v i) (v k) ≠ C.zero
  ((∀ i, Z x i → Z y i) → P x → P y) ∧
  ((∀ i, Z x i ↔ Z y i) → (P x ↔ P y)) ∧
  ((∀ i, Z z i ↔ Z x i ∧ Z y i) → P x → P y → P z) ∧
  ((∀ i, Z x i ↔ ¬ Z y i) → (P x ↔ ¬ P y)) ∧
  (P x → ∀ k, ∃ i, gt i k ∧ Z x i) ∧
  (∀ k, (∀ i, gt i k → (Z x i ↔ Z y i)) → (P x ↔ P y))

theorem FilterTests.tail_mono (h : C.FilterTests u) (x y : C.Real) (k : C.Num)
    (a : ∀ i, C.binary Primrec.nat_sub i k ≠ C.zero →
      C.read x i = C.zero → C.read y i = C.zero)
    (hx : C.answer u x = C.zero) : C.answer u y = C.zero := by
  by_contra hy
  obtain ⟨z,hz,b⟩ := h.complement hy
  obtain ⟨i,lt,ix,iz⟩ := h.joint hx hz k
  rw [b,C.bar_zero] at iz
  exact iz (a i lt ix)

theorem FilterTests.tail_iff (h : C.FilterTests u) (x y : C.Real) (k : C.Num)
    (a : ∀ i, C.binary Primrec.nat_sub i k ≠ C.zero →
      (C.read x i = C.zero ↔ C.read y i = C.zero)) :
    C.answer u x = C.zero ↔ C.answer u y = C.zero :=
  ⟨h.tail_mono x y k (fun i m => (a i m).mp),h.tail_mono y x k (fun i m => (a i m).mpr)⟩

theorem FilterTests.matrix (h : C.FilterTests u) {ι : Type} {v : ι → C.Num}
    (s : Function.Surjective v) (x y z : C.Real) : C.FilterMatrix u x y z v := by
  unfold FilterMatrix
  dsimp only
  refine ⟨fun a => h.tail_mono x y C.zero ?_,fun a => h.tail_iff x y C.zero ?_,?_,
    fun a => h.opposite x y C.zero ?_,?_,fun k a => h.tail_iff x y (v k) ?_⟩
  · exact s.forall.mpr fun i _ => a i
  · exact s.forall.mpr fun i _ => a i
  · intro a hx hy
    obtain ⟨w,hw,b⟩ := h.intersection hx hy
    refine h.tail_mono w z C.zero ?_ hw
    intro i _ hi
    obtain ⟨j,rfl⟩ := s i
    exact (a j).mpr ((C.max_zero _ _).mp ((b _).symm.trans hi))
  · exact s.forall.mpr fun i _ => a i
  · intro hx k
    obtain ⟨i,l,r⟩ := h.unbounded hx (v k)
    obtain ⟨j,rfl⟩ := s i
    exact ⟨j,l,r⟩
  · exact s.forall.mpr a

theorem filterTests_iff :
    C.FilterTests u ↔ ∀ x y z : C.Real, C.FilterMatrix u x y z id := by
  refine ⟨fun h => h.matrix Function.surjective_id, fun a => ⟨?_,?_,?_⟩⟩
  · exact fun {x} => (a x x x).2.2.2.2.1
  · intro x y hx hy
    obtain ⟨z,e⟩ := C.zip Primrec.nat_max x y
    exact ⟨z,(a x y z).2.2.1 (fun i => (iff_of_eq (congrArg (· = C.zero) (e i))).trans
      (C.max_zero _ _)) hx hy,e⟩
  · intro x hx
    obtain ⟨y,e⟩ := C.pointwise (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id) x
    have op := (a y x x).2.2.2.1
    exact ⟨y,(op fun i => (iff_of_eq (congrArg (· = C.zero) (e i))).trans (C.bar_zero _)).mpr hx,e⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
