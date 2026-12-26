module

public import Idempotent_Ultrafilters.UniverseSmall
public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.RawGather
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Descending enumerations of transitive sets

Record membership between the outputs of an enumeration as a single real.
The enumeration may repeat values or include extraneous entries. The
smaller model reconstructs a partial enumeration by bounded separation:
an index names a set if some internal relation matches its predecessors
to the elements of the set in both directions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V} {X : V}

namespace CountableCode

variable {E : Set ℕ} {C D x y : V} {i k : ℕ}

/-- Encode the pullback of membership along a totalized enumeration. -/
theorem encode (h : TransitiveZF M) (hs : SmallSet M X) :
    ∃ E ∈ reals M, ∃ F : ℕ → V, (∀ x ∈ X, ∃ i, F i = x) ∧
      ∀ i j, Bases.cell i j ∈ E ↔ F i ∈ F j := by
  obtain ⟨f,hf,hu,ht⟩ := hs
  let F (i : ℕ) := applyGraph f (nat i)
  let E := {n | ∃ i j, Bases.cell i j = n ∧ F i ∈ F j}
  have hd : Definable M (fun v : Env 1 => ∃ i j, Bases.cell i j = num (v 0) ∧ F i ∈ F j) := by
    apply exNat h
    apply exNat h
    have i := ((first M 1).num h).lift
    have j := (first M 2).num h
    have n := ((first M 0).num h).lift.lift
    exact (((numbered h i j).eq n).congr fun _ _ => nat_inj.eq_iff).and
      (((Term.param hf).app i h (fun _ _ => hu)).mem ((Term.param hf).app j h (fun _ _ => hu)))
  have he : E ∈ reals M := (realAbstraction h (fun _ : Env 0 => fun n => n ∈ E)
    hd).closed Fin.elim0 (fun i => Fin.elim0 i)
  refine ⟨E,he,F,?_,fun i j => ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := ht x hx
    exact ⟨i,hu.apply_eq hi⟩
  · constructor
    · rintro ⟨a,b,e,hab⟩
      obtain ⟨rfl,rfl⟩ := Bases.cell_injective e
      exact hab
    · exact fun e => ⟨i,j,rfl,e⟩

def Matches (E : Set ℕ) (C : V) (i : ℕ) (x : V) :=
  (∀ j : ℕ, Bases.cell j i ∈ E → ∃ y ∈ x, ZFSet.pair (nat j) y ∈ C) ∧
  (∀ y ∈ x, ∃ j : ℕ, Bases.cell j i ∈ E ∧ ZFSet.pair (nat j) y ∈ C)

def Simulation (E : Set ℕ) (X C : V) :=
  ∀ i : ℕ, ∀ x ∈ X, ZFSet.pair (nat i) x ∈ C → Matches E C i x

def Solved (M : Set V) (E : Set ℕ) (X : V) (i : ℕ) (x : V) :=
  ∃ C ∈ M, Simulation E X C ∧ ZFSet.pair (nat i) x ∈ C

theorem matches_def (h : TransitiveZF M) (he : E ∈ reals M)
    {c a : Env k → V} {u : Env k → ℕ} (hc : Term M c) (hu : Number M u) (ha : Term M a) :
    Definable M (fun v => Matches E (c v) (u v) (a v)) := by
  unfold Matches
  apply Definable.and
  · apply allNat h
    have j := (first M k).num h
    have t : RealTerm M (fun _ : Env (k+1) => E) := Term.param he
    apply (FilterTest.digit (numbered h j hu.lift) t).imp
    apply Tower.bex h ha.weaken
    exact hc.weaken.weaken.relation j.lift (first M (k+1)) h
  · apply Tower.ball h ha
    apply exNat h
    have j := (first M (k+1)).num h
    have t : RealTerm M (fun _ : Env (k+2) => E) := Term.param he
    exact (FilterTest.digit (numbered h j hu.lift.lift) t).and
      (hc.weaken.weaken.relation j (first M k).weaken h)

theorem simulation_def (h : TransitiveZF M) (he : E ∈ reals M) (hx : X ∈ M)
    {c : Env k → V} (hc : Term M c) :
    Definable M (fun v => Simulation E X (c v)) := by
  unfold Simulation
  apply allNat h
  apply Tower.ball h (Term.param hx)
  have i := ((first M k).num h).lift
  have a := first M (k+1)
  exact (hc.weaken.weaken.relation i a h).imp (matches_def h he hc.weaken.weaken i a)

theorem solved_def (h : TransitiveZF M) (he : E ∈ reals M) (hx : X ∈ M)
    {u : Env k → ℕ} {a : Env k → V} (hu : Number M u) (ha : Term M a) :
    Definable M (fun v => Solved M E X (u v) (a v)) := by
  unfold Solved
  apply Hierarchy.exValue
  have c := first M k
  exact (simulation_def h he hx c).and (c.relation hu.lift ha.weaken h)

theorem Matches.mono (hm : Matches E C i x)
    (hs : ∀ j : ℕ, ∀ y ∈ x, ZFSet.pair (nat j) y ∈ C → ZFSet.pair (nat j) y ∈ D) :
    Matches E D i x := by
  constructor
  · intro j he
    obtain ⟨y,hy,hm'⟩ := hm.1 j he
    exact ⟨y,hy,hs _ _ hy hm'⟩
  · intro y hy
    obtain ⟨j,he,hm'⟩ := hm.2 y hy
    exact ⟨j,he,hs _ _ hy hm'⟩

theorem Simulation.unique (ho : X.IsTransitive)
    (hc : Simulation E X C) (hd : Simulation E X D) (hx : x ∈ X) (hy : y ∈ X)
    (hu : ZFSet.pair (nat i) x ∈ C) (hv : ZFSet.pair (nat i) y ∈ D) : x = y := by
  induction x using ZFSet.inductionOn generalizing y i with
  | h x ih =>
    have a := hc i x hx hu
    have b := hd i y hy hv
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨j,hji,e⟩ := a.2 z hz
      obtain ⟨w,hw,f⟩ := b.1 j hji
      have eq := ih z hz (ho.subset_of_mem hx hz) (ho.subset_of_mem hy hw) e f
      rwa [eq]
    · intro hz
      obtain ⟨j,hji,e⟩ := b.2 z hz
      obtain ⟨w,hw,f⟩ := a.1 j hji
      have eq := ih w hw (ho.subset_of_mem hx hw) (ho.subset_of_mem hy hz) f e
      rwa [← eq]

/-- The union of all internal simulations on the intended domain is
itself internal, and a simulation. No collection of selected certificates
is necessary. -/
theorem largest (h : TransitiveZF M) (he : E ∈ reals M) (hx : X ∈ M)
    (ho : X.IsTransitive) :
    ∃ C ∈ M, Simulation E X C ∧
      ∀ a b, ZFSet.pair a b ∈ C ↔ a ∈ ZFSet.omega ∧ b ∈ X ∧ Solved M E X (num a) b := by
  obtain ⟨C,hc,heq⟩ := relation_set h h.infinity hx
    (R := fun a b => Solved M E X (num a) b)
    (solved_def h he hx ((first M 1).num h) (first M 0).weaken)
  have law (a b : V) : ZFSet.pair a b ∈ C ↔
      a ∈ ZFSet.omega ∧ b ∈ X ∧ Solved M E X (num a) b := by
    rw [heq]
    constructor
    · rintro ⟨_,ha,_,hb,hs,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact ⟨ha,hb,hs⟩
    · exact fun e => ⟨_,e.1,_,e.2.1,e.2.2,rfl⟩
  refine ⟨C,hc,?_,law⟩
  intro i x hxm hm
  have hs := ((law _ _).mp hm).2.2
  rw [num_nat] at hs
  obtain ⟨D,hd,hd',hm'⟩ := hs
  apply (hd' _ _ hxm hm').mono
  intro j y hy hxy
  rw [law,num_nat]
  exact ⟨nat_mem_omega _,ho.subset_of_mem hxm hy,D,hd,hd',hxy⟩

theorem extend (h : TransitiveZF M) (hc : C ∈ M) (hs : Simulation E X C)
    (hx : x ∈ M) (hm : Matches E C i x) : Solved M E X i x := by
  refine ⟨_,insert_mem h (ordered_mem h (nat_mem_model h i) hx) hc,?_,ZFSet.mem_insert _ _⟩
  intro j y hy he
  have hj : Matches E C j y := by
    rcases ZFSet.mem_insert_iff.mp he with e|e
    · obtain ⟨en,rfl⟩ := ZFSet.pair_inj.mp e
      rwa [nat_inj en]
    · exact hs _ _ hy e
  exact hj.mono fun _ _ _ => ZFSet.mem_insert_of_mem _

theorem reconstruct (h : TransitiveZF M) (he : E ∈ reals M) (hx : X ∈ M)
    (ho : X.IsTransitive) {F : ℕ → V} (hs : ∀ x ∈ X, ∃ i, F i = x)
    (hr : ∀ i j, Bases.cell i j ∈ E ↔ F i ∈ F j) : SmallSet M X := by
  obtain ⟨C,hc,hd,law⟩ := largest h he hx ho
  have complete (x : V) (hxm : x ∈ X) (i : ℕ) (hi : F i = x) : ZFSet.pair (nat i) x ∈ C := by
    induction x using ZFSet.inductionOn generalizing i with
    | h x ih =>
      rw [law,num_nat]
      refine ⟨nat_mem_omega _,hxm,extend h hc hd (h.transitive hx hxm) ⟨?_,?_⟩⟩
      · intro j hj
        have hy := (hr _ _).mp hj
        rw [hi] at hy
        exact ⟨F j,hy,ih _ hy (ho.subset_of_mem hxm hy) j rfl⟩
      · intro y hy
        have hym := ho.subset_of_mem hxm hy
        obtain ⟨j,hj⟩ := hs y hym
        exact ⟨j,(hr j i).mpr (by rwa [hi,hj]),ih _ hy hym j hj⟩
  refine ⟨C,hc,?_,?_⟩
  · intro a x y hax hay
    obtain ⟨ha,hxm,_⟩ := (law _ _).mp hax
    have hym := ((law _ _).mp hay).2.1
    obtain ⟨i,rfl⟩ := mem_omega.mp ha
    exact hd.unique ho hd hxm hym hax hay
  · intro x hxm
    obtain ⟨i,hi⟩ := hs x hxm
    exact ⟨i,complete x hxm i hi⟩

end CountableCode

/-- Shared reals suffice to descend countability for every transitive
set in the smaller model. The descent direction does not need inclusion. -/
theorem small_transitive_iff (h : TransitiveZF M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (hs : reals M = reals N) {X : V} (hx : X ∈ M) (ho : X.IsTransitive) :
    SmallSet M X ↔ SmallSet N X := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨f,sub hf,he⟩
  · intro ht
    obtain ⟨E,he,F,hf,hr⟩ := CountableCode.encode hn ht
    rw [← hs] at he
    exact CountableCode.reconstruct h he hx ho hf hr

theorem small_ordinal_iff (h : TransitiveZF M) (hn : TransitiveZF N)
    (sub : M ⊆ N) (hs : reals M = reals N) {X : V} (hx : X ∈ M) (ho : X.IsOrdinal) :
    SmallSet M X ↔ SmallSet N X :=
  small_transitive_iff h hn sub hs hx ho.isTransitive

end Idempotent_Ultrafilters.Universe
