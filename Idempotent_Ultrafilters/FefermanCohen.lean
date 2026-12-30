module

public import Idempotent_Ultrafilters.InnerSmall
public import Idempotent_Ultrafilters.CollapseContinuum
public import Idempotent_Ultrafilters.RelativeLReals
public import Idempotent_Ultrafilters.IntermediateSums

/-!
# Countably many Cohen reals, with labelled binary coordinates

Use pairwise distinct two-point alphabets `{n, ω}` so that the finite
function order and its restrictions are literally the collapse sites.
On row `n`, `n` means zero and `ω` means one. Rows are natural numbers,
columns are natural numbers, and stronger conditions extend graphs.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V}

noncomputable def alphabet (i : ℕ) : V := {nat i, ZFSet.omega}

noncomputable def rows : V := ZFSet.range alphabet

theorem omega_ne (i : ℕ) : nat i ≠ ZFSet.omega :=
  fun e => ZFSet.mem_irrefl _ (show nat i ∈ nat i from e.symm ▸ nat_mem_omega i)

theorem alphabet_inj : Function.Injective alphabet := by
  intro i j e
  have h : nat i ∈ alphabet j := e ▸ (ZFSet.mem_pair.mpr (Or.inl rfl) : nat i ∈ alphabet i)
  exact nat_inj ((ZFSet.mem_pair.mp h).resolve_right (omega_ne i))

theorem rows_mem (h : TransitiveZF M) : rows ∈ M := by
  obtain ⟨u,hu,eu⟩ := ((first M 0).unordered (Term.param h.infinity) h).image h h.infinity
  suffices u = rows by rwa [← this]
  apply ZFSet.ext
  intro x
  rw [eu,rows,ZFSet.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨n,rfl⟩ := mem_omega.mp hi
    exact ⟨n,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,nat_mem_omega i,rfl⟩

noncomputable def bit (i j : ℕ) (b : Bool) : V :=
  ZFSet.pair (ZFSet.pair (alphabet i) (nat j)) (if b then ZFSet.omega else nat i)

theorem row_iff (z : V) : Row rows z ↔ ∃ i j b, bit i j b = z := by
  constructor
  · rintro ⟨X,hx,k,hk,y,hy,rfl⟩
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨j,rfl⟩ := mem_omega.mp hk
    rcases ZFSet.mem_pair.mp hy with rfl | rfl
    · exact ⟨i,j,false,rfl⟩
    · exact ⟨i,j,true,rfl⟩
  · rintro ⟨i,j,b,rfl⟩
    refine ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,_,nat_mem_omega j,
      if b then ZFSet.omega else nat i,?_,rfl⟩
    cases b <;> simp [alphabet]

noncomputable abbrev cohen (h : TransitiveZF M) := site h (rows_mem h)

theorem small (h : TransitiveZF M) : SmallSet M (cohen h).carrier := by
  have sr : SmallSet M rows :=
    SmallSet.by_term h (f := alphabet) (((first M 0).num h).unordered (Term.param h.infinity) h)
      fun _ hx => ZFSet.mem_range.mp hx
  have sy := (SmallSet.omega h).insert h h.infinity
  obtain ⟨L,ml,el⟩ := cross_mem h (rows_mem h) h.infinity
  have sl := sr.cross h (SmallSet.omega h) ml (fun z hz => (el z).mp hz)
  obtain ⟨A,ma,ea⟩ := cross_mem h ml (insert_mem h h.infinity h.infinity)
  have sa := sl.cross h sy ma (fun z hz => (ea z).mp hz)
  apply SmallSet.finite_sets h ma sa
  intro p hp
  obtain ⟨q,rfl⟩ := ((cohen h).elements _).mp hp
  refine ⟨(Collapse.decode rows q).fin,?_⟩
  intro z hz
  obtain ⟨i,j,b,rfl⟩ := (row_iff _).mp ((Collapse.decode rows q).row z hz)
  refine (ea _).mpr ⟨_,(el _).mpr ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,_,nat_mem_omega j,rfl⟩,
    if b then ZFSet.omega else nat i,?_,rfl⟩
  cases b <;> simp

end Idempotent_Ultrafilters.Universe.Feferman
