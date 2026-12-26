module

public import Idempotent_Ultrafilters.BasisStructurePlain

/-! # Realizing the membership code as an actual transitive set

The recursion uses external well-foundedness, justified for the
two-sorted test by the absoluteness of the minimum condition.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisStructure

open ForcingName

variable {M : Set V} {φ : Formula 2} {r X Y : Set ℕ} {f : ℕ → ℕ} {x : ℕ}

noncomputable def decode (wf : WellFounded (edge r)) : ℕ → V :=
  wf.fix fun j ih => ZFSet.range fun i : {i // edge r i j} => ih i.val i.property

theorem mem_decode (wf : WellFounded (edge r)) {i : ℕ} {z : V} :
    z ∈ decode wf i ↔ ∃ j, edge r j i ∧ decode wf j = z := by
  unfold decode
  rw [WellFounded.fix_eq,ZFSet.mem_range]
  exact ⟨fun ⟨j,e⟩ => ⟨j.val,j.property,e⟩,fun ⟨j,p,e⟩ => ⟨⟨j,p⟩,e⟩⟩

theorem decode_injective (wf : WellFounded (edge r)) (he : Extensional r) :
    Function.Injective (decode wf) := by
  intro i
  induction i using wf.induction with
  | h i ih =>
    intro j e
    apply he
    intro k
    constructor
    · intro p
      have m : decode wf k ∈ decode wf i := (mem_decode wf).mpr ⟨k,p,rfl⟩
      rw [e] at m
      obtain ⟨l,q,u⟩ := (mem_decode wf).mp m
      rwa [ih k p u.symm]
    · intro p
      have m : decode wf k ∈ decode wf j := (mem_decode wf).mpr ⟨k,p,rfl⟩
      rw [← e] at m
      obtain ⟨l,q,u⟩ := (mem_decode wf).mp m
      rwa [← ih l q u]

theorem decode_edge (wf : WellFounded (edge r)) (he : Extensional r) (i j : ℕ) :
    edge r i j ↔ decode wf i ∈ decode wf j := by
  rw [mem_decode]
  exact ⟨fun p => ⟨i,p,rfl⟩,fun ⟨k,p,e⟩ => decode_injective wf he e ▸ p⟩

theorem Numerals.nat_eq (hn : Numerals r f) (wf : WellFounded (edge r)) (n : ℕ) :
    decode wf (f n) = nat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    ext z
    rw [mem_decode,mem_nat_iff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨m,hm,rfl⟩ := (hn n i).mp hi
      exact ⟨m,hm,(ih m hm).symm⟩
    · rintro ⟨m,hm,rfl⟩
      exact ⟨_,(hn n _).mpr ⟨m,hm,rfl⟩,ih m hm⟩

theorem Names.real_eq (hx : Names r f x X) (hn : Numerals r f) (wf : WellFounded (edge r)) :
    decode wf x = real X := by
  ext z
  rw [mem_decode,mem_real_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨m,hm,rfl⟩ := (hx i).mp hi
    exact ⟨m,hm,(hn.nat_eq wf m).symm⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨_,(hx _).mpr ⟨m,hm,rfl⟩,hn.nat_eq wf m⟩

theorem Represents.sound (e : Represents M φ X Y) :
    ∃ D : Set V, (∀ x ∈ D, ∀ y ∈ x, y ∈ D) ∧ real X ∈ D ∧ real Y ∈ D ∧
      φ.sat D (Fin.cons (real X) (Fin.cons (real Y) Fin.elim0)) := by
  obtain ⟨r,_,wf,ext,f,_,hn,x,y,hx,hy,hs⟩ := e
  have ex := hx.real_eq hn wf
  have ey := hy.real_eq hn wf
  refine ⟨Set.range (decode wf),?_,⟨x,ex⟩,⟨y,ey⟩,?_⟩
  · rintro _ ⟨i,rfl⟩ z hz
    obtain ⟨j,_,eq⟩ := (mem_decode wf).mp hz
    exact ⟨j,eq⟩
  · have a := (sat_map (decode_injective wf ext) (decode_edge wf ext) φ _).mp hs
    have p : decode wf ∘ Fin.cons x (Fin.cons y Fin.elim0) =
        Fin.cons (real X) (Fin.cons (real Y) Fin.elim0) := by
      funext i
      cases i using Fin.cases with
      | zero => exact ex
      | succ j =>
        cases j using Fin.cases with
        | zero => exact ey
        | succ j => exact Fin.elim0 j
    rwa [p] at a

end Idempotent_Ultrafilters.Universe.BasisStructure
