module

public import Idempotent_Ultrafilters.InnerSmallBase
public import Idempotent_Ultrafilters.UniverseCompress
public import Idempotent_Ultrafilters.CollapseSite

/-!
# Countability of a collapse on a countable ordinal

An enumeration of the ordinal enumerates ordered triples of coordinates
and values. Finite subsets of this enumerable alphabet can then be
enumerated by binary supports. The partial-function conditions are a
subfamily, so this argument needs no choice inside the smaller model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M W : Set V} {A B C : V}

theorem SmallSet.omega (h : TransitiveZF M) : SmallSet M ZFSet.omega :=
  SmallSet.by_term h (f := nat) ((first M 0).num h) fun _ hx => mem_omega.mp hx

theorem SmallSet.cross (h : TransitiveZF M) (ha : SmallSet M A) (hb : SmallSet M B)
    (hc : C ∈ M) (he : ∀ z ∈ C, ∃ x ∈ A, ∃ y ∈ B, ZFSet.pair x y = z) :
    SmallSet M C := by
  obtain ⟨f,hf,hu,ht⟩ := ha
  obtain ⟨g,hg,hv,hr⟩ := hb
  let R (x z : V) := ∃ i j, nat (Bases.cell i j) = x ∧
    ZFSet.pair (applyGraph f (nat i)) (applyGraph g (nat j)) = z
  have test : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply exNat h
    apply exNat h
    have i := ((first M 2).num h).lift
    have j := (first M 3).num h
    have x := (Term.param hf).app i h (fun _ _ => hu)
    have y := (Term.param hg).app j h (fun _ _ => hv)
    exact ((numbered h i j).eq (first M 1).weaken.weaken).and
      ((x.pair y h).eq (first M 0).weaken.weaken.weaken)
  obtain ⟨t,hm,et⟩ := relation_set h h.infinity hc (R := R) test
  refine ⟨t,hm,?_,?_⟩
  · intro x y z hxy hxz
    obtain ⟨a,_,b,_,⟨i,j,e,u⟩,eq⟩ := (et _).mp hxy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨c,_,d,_,⟨k,l,e',v⟩,eq⟩ := (et _).mp hxz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective (nat_inj (e.trans e'.symm))
    exact u.symm.trans v
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := he z hz
    obtain ⟨i,hi⟩ := ht _ hx
    obtain ⟨j,hj⟩ := hr _ hy
    exact ⟨Bases.cell i j,(et _).mpr ⟨_,nat_mem_omega _,_,hz,
      ⟨i,j,rfl,by rw [hu.apply_eq hi,hv.apply_eq hj]⟩,rfl⟩⟩

namespace SmallSet

private noncomputable def chunk (A f : V) (n : ℕ) : V :=
  ZFSet.sep (fun x => ∃ i, n.testBit i = true ∧ applyGraph f (nat i) = x) A

private theorem chunk_term (h : TransitiveZF M) (ha : A ∈ M) {f : V}
    (hf : f ∈ M) (hu : Functional f) :
    Term M (fun v : Env 1 => chunk A f (num (v 0))) := by
  unfold chunk
  apply WellOrdering.restrictTerm h ha
  apply exNat h
  have i := (first M 2).num h
  have n := ((first M 0).num h).lift.lift
  exact (bit_def h n i).and
    (((Term.param hf).app i h (fun _ _ => hu)).eq (first M 1).weaken)

private theorem finite_bits (s : Set ℕ) (hs : s.Finite) :
    ∃ n : ℕ, ∀ i, n.testBit i = true ↔ i ∈ s := by
  refine ⟨∑ j ∈ hs.toFinset, 2 ^ j,?_⟩
  intro i
  rw [← Nat.mem_bitIndices,← List.mem_toFinset,Finset.toFinset_bitIndices_sum_two_pow,
    Set.Finite.mem_toFinset]

theorem finite_sets (h : TransitiveZF M) (ha : A ∈ M) (hs : SmallSet M A)
    (he : ∀ b ∈ B, FiniteV b ∧ b ⊆ A) : SmallSet M B := by
  obtain ⟨f,hf,hu,ht⟩ := hs
  apply by_term h (f := chunk A f) (chunk_term h ha hf hu)
  intro b hb
  obtain ⟨hf',hsub⟩ := he b hb
  let I := {x | x ∈ b}
  let i (x : I) := (ht x.val (hsub x.property)).choose
  have eq (x : I) : applyGraph f (nat (i x)) = x.val :=
    hu.apply_eq (ht x.val (hsub x.property)).choose_spec
  have : Finite I := hf'.to_subtype
  obtain ⟨n,hn⟩ := finite_bits (Set.range i) (Set.finite_range i)
  refine ⟨n,ZFSet.ext ?_⟩
  intro x
  rw [chunk,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,j,hj,rfl⟩
    obtain ⟨z,rfl⟩ := (hn j).mp hj
    rw [eq]
    exact z.property
  · intro hx
    let z : I := ⟨x,hx⟩
    exact ⟨hsub hx,i z,(hn _).mpr ⟨z,rfl⟩,eq z⟩

end SmallSet

namespace Collapse

theorem small_carrier (hn : TransitiveZF M) {b : V} (hb' : b ∈ M) (ho : b.IsOrdinal)
    (ht : SmallSet M b) : SmallSet M (site hn hb').carrier := by
  obtain ⟨L,hl,el⟩ := cross_mem hn hb' hn.infinity
  obtain ⟨A,ha,ea⟩ := cross_mem hn hl hb'
  have hL := ht.cross hn (SmallSet.omega hn) hl (fun z hz => (el z).mp hz)
  have hA := hL.cross hn ht ha (fun z hz => (ea z).mp hz)
  apply SmallSet.finite_sets hn ha hA
  intro p hp
  obtain ⟨q,rfl⟩ := ((site hn hb').elements _).mp hp
  refine ⟨(decode b q).fin,?_⟩
  intro z hz
  obtain ⟨X,hX,i,hi,y,hy,rfl⟩ := (decode b q).row z hz
  exact (ea _).mpr ⟨_,(el _).mpr ⟨_,hX,_,hi,rfl⟩,y,ho.mem_trans hy hX,rfl⟩

end Collapse

end Idempotent_Ultrafilters.Universe
