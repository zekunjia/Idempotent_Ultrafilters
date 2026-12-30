module

public import Idempotent_Ultrafilters.LawGroundMassCode
public import Idempotent_Ultrafilters.LawWindowRealizeBits

/-! # Finite truth tables coded by two ground sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

def tables (N : Set V) := ZFSet.prod (masks N) (internalPower N (masks N))

theorem tables_mem (h : TransitiveZF N) : tables N ∈ N :=
  ((Term.param (masks_mem h)).product (Term.param (internalPower_mem h (masks_mem h)))
    h).closed Fin.elim0 (fun i => Fin.elim0 i)

noncomputable def trace (F : V) (z : ℕ → Bool) :=
  ZFSet.sep (fun i => z (num i) = true) F

def table (t : V) : Set (ℕ → Bool) :=
  {z | trace (leftPart t) z ∈ rightPart t}

theorem clopen {t : V} (ht : FiniteV (leftPart t)) : IsClopen (table t) := by
  let F := leftPart t
  have : Finite (Member F) := ht.to_subtype
  let f (z : ℕ → Bool) (j : Member F) := z (num j.val)
  let U : Set (Member F → Bool) := f '' table t
  have e : table t = f ⁻¹' U := by
    ext z
    refine ⟨fun a => ⟨_,a,rfl⟩,?_⟩
    rintro ⟨y,a,b⟩
    have q : trace F y = trace F z := by
      ext i
      simp only [trace,ZFSet.mem_sep]
      exact and_congr_right fun hi =>
        iff_of_eq (congrArg (· = true) (congrFun b ⟨i,hi⟩))
    exact (show trace F z ∈ rightPart t by rwa [← q])
  rw [e]
  exact (isClopen_discrete U).preimage (continuous_pi fun i => continuous_apply _)

theorem from_table (h : TransitiveZF N) (J : Finset ℕ) (A : Set (J → Bool)) :
    ∃ t ∈ tables N, FiniteV (leftPart t) ∧ table t = (Law.Cube.Event.table J A).body := by
  obtain ⟨F,mF,eq⟩ := finite_collection h (J.finite_toSet.image nat) (by
    rintro _ ⟨_,_,rfl⟩
    exact nat_mem_model h _)
  have fs : F ⊆ ZFSet.omega := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := (eq z).mp hz
    exact nat_mem_omega _
  have ff : FiniteV F := (J.finite_toSet.image nat).subset (fun z => (eq z).mp)
  let encode (a : J → Bool) := ZFSet.sep (fun i => ∃ j : J, nat j.val = i ∧ a j = true) F
  have em (a : J → Bool) : encode a ∈ masks N := by
    have s : encode a ⊆ F := fun _ e => (ZFSet.mem_sep.mp e).1
    exact mem_masks.mpr ⟨finiteV_mem h (ff.subset s)
      (fun _ e => h.transitive mF (s e)),fun _ e => fs (s e)⟩
  have inj : Function.Injective encode := by
    intro a b e
    have u (c : J → Bool) (j : J) : nat j.val ∈ encode c ↔ c j = true := by
      unfold encode
      rw [ZFSet.mem_sep,and_iff_right ((eq _).mpr ⟨_,j.property,rfl⟩)]
      exact ⟨by rintro ⟨l,h,t⟩; rwa [← Subtype.ext (nat_inj h)],fun t => ⟨j,rfl,t⟩⟩
    funext j
    rw [Bool.eq_iff_iff,← u,← u,e]
  obtain ⟨T,mT,eT⟩ := finite_collection h ((Set.toFinite A).image encode) (by
    rintro _ ⟨a,_,rfl⟩
    exact (mem_masks.mp (em a)).1)
  have tm : T ∈ internalPower N (masks N) := by
    refine mem_internalPower.mpr ⟨mT,?_⟩
    intro z hz
    obtain ⟨a,_,rfl⟩ := (eT _).mp hz
    exact em a
  refine ⟨_,ZFSet.pair_mem_prod.mpr ⟨mem_masks.mpr ⟨mF,fs⟩,tm⟩,?_,?_⟩
  · rwa [leftPart_pair]
  ext z
  have q : trace F z = encode (J.restrict z) := by
    ext i
    unfold encode
    rw [trace,ZFSet.mem_sep,ZFSet.mem_sep]
    refine and_congr_right fun hi => ?_
    obtain ⟨j,hj,rfl⟩ := (eq i).mp hi
    rw [num_nat]
    refine ⟨fun e => ⟨⟨j,hj⟩,rfl,e⟩,?_⟩
    rintro ⟨l,a,b⟩
    rwa [← nat_inj a]
  rw [table,mem_ofPred_eq,leftPart_pair,rightPart_pair,eT,q]
  exact inj.mem_set_image

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.GroundMass
