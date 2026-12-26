module

public import Idempotent_Ultrafilters.UniverseSmall
public import Idempotent_Ultrafilters.UniverseDiagonal
public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.RawGather

/-! # Internal countable unions of enumerable sets

Collection first bounds the possible witnesses without selecting them.
Pointed dependent choice picks a sequence of witnesses inside the
model. Pairing the two natural-number arguments then gives a single
enumeration of the union.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

theorem choose_sequence (h : TransitiveZF M) (hc : DependentChoice M)
    {P : ℕ → V → Prop} (hp : Definable M (fun v : Env 2 => P (num (v 0)) (v 1)))
    (he : ∀ i, ∃ x ∈ M, P i x) :
    ∃ s : ℕ → V, omegaGraph s ∈ M ∧ ∀ i, P i (s i) := by
  have total (x) (_ : x ∈ ZFSet.omega) := he (num x)
  obtain ⟨B,hb,hB⟩ := collect h (R := fun x y => P (num x) y)
    (hp.reindex (Fin.cons (1 : Fin 2) (fun _ : Fin 1 => 0))) h.infinity total
  obtain ⟨A,ha,hA⟩ := relation_set h h.infinity hb (R := fun x y => P (num x) y) hp
  have state (z) : z ∈ A ↔ ∃ i : ℕ, ∃ x ∈ B, P i x ∧ ZFSet.pair (nat i) x = z := by
    rw [hA]
    constructor
    · rintro ⟨a,hma,x,hx,hh,e⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hma
      exact ⟨i,x,hx,by rwa [num_nat] at hh,e⟩
    · rintro ⟨i,x,hx,hh,e⟩
      exact ⟨_,nat_mem_omega i,x,hx,by rwa [num_nat],e⟩
  have any (i) : ∃ x ∈ B, P i x := by
    simpa only [num_nat] using hB (nat i) (nat_mem_omega i)
  let Next (x y : V) := ∃ i : ℕ, ∃ a ∈ B, ∃ b ∈ B,
    ZFSet.pair (nat i) a = x ∧ ZFSet.pair (nat (i+1)) b = y
  have hd : Definable M (fun v : Env 2 => Next (v 0) (v 1)) := by
    unfold Next
    apply exNat h
    apply Tower.bex h (Term.param hb)
    apply Tower.bex h (Term.param hb)
    have i := ((first M 2).num h).lift.lift
    exact ((i.pair (first M 3).weaken h).eq (first M 1).weaken.weaken.weaken).and
      (((Number.succ i h).pair (first M 4) h).eq (Term.var M (4 : Fin 5)))
  obtain ⟨R,hr,hR⟩ := relation_set h ha ha (R := Next) hd
  have ht : Serial A R := by
    intro x hx
    obtain ⟨i,a,ha',_,rfl⟩ := (state x).mp hx
    obtain ⟨b,hb',hp'⟩ := any (i+1)
    have hy := (state _).mpr ⟨_,b,hb',hp',rfl⟩
    exact ⟨_,hy,(hR _).mpr ⟨_,hx,_,hy,⟨i,a,ha',b,hb',rfl,rfl⟩,rfl⟩⟩
  obtain ⟨a,hma,hpa⟩ := any 0
  obtain ⟨u,hu,h0,hm,hstep⟩ := hc A ha R hr ht _ ((state _).mpr ⟨0,a,hma,hpa,rfl⟩)
  choose k s _ hP hu' using fun i => (state _).mp (hm i)
  have index (i) : k i = i := by
    induction i with
    | zero => exact nat_inj (ZFSet.pair_inj.mp ((hu' 0).trans h0)).1
    | succ i ih =>
      obtain ⟨x,_,y,_,⟨n,b,_,c,_,hx,hy⟩,e⟩ := (hR _).mp (hstep i)
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      have h1 := nat_inj (ZFSet.pair_inj.mp (hx.trans (hu' i).symm)).1
      have h2 := nat_inj (ZFSet.pair_inj.mp ((hu' (i+1)).trans hy.symm)).1
      rw [h2,h1,ih]
  have eq : (fun i => ZFSet.pair (nat i) (s i)) = u :=
    funext fun i => by simpa only [index] using hu' i
  exact ⟨s,by rw [omegaGraph,eq]; exact Fusion.range_mem h hu,
    fun i => by simpa only [index] using hP i⟩

/-- The sequence of enumerations is selected internally, with the outer
and inner indices encoded injectively into a single natural number. -/
theorem SmallSet.union (h : TransitiveZF M) (hc : DependentChoice M)
    {s : ℕ → V} (hs : omegaGraph s ∈ M) (ht : ∀ n, SmallSet M (s n)) :
    SmallSet M (ZFSet.sUnion (ZFSet.range s)) := by
  let P (i : ℕ) (f : V) := Functional f ∧ ∀ a ∈ s i, ∃ n : ℕ, ZFSet.pair (nat n) a ∈ f
  have hd : Definable M (fun v : Env 2 => P (num (v 0)) (v 1)) := by
    let f := Term.var M (1 : Fin 2)
    apply (functional_def h f).and
    apply Tower.ball h (Diagonal.term h hs ((first M 1).num h))
    apply exNat h
    exact f.weaken.weaken.relation ((first M 3).num h) (first M 2).weaken h
  obtain ⟨f,hf,he⟩ := choose_sequence h hc (P := P) hd ht
  let R (x y : V) := ∃ i j : ℕ, nat (Bases.cell i j) = x ∧ ZFSet.pair (nat j) y ∈ f i
  have hr : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply exNat h
    apply exNat h
    have i := ((first M 2).num h).lift
    have j := (first M 3).num h
    exact ((numbered h i j).eq (first M 1).weaken.weaken).and
      ((Diagonal.term h hf i).relation j (Term.var M (3 : Fin 4)) h)
  have hU := h.unions _ (Fusion.range_mem h hs)
  obtain ⟨g,hg,hg'⟩ := relation_set h h.infinity hU (R := R) hr
  refine ⟨g,hg,?_,?_⟩
  · intro x y z hy hz
    obtain ⟨a,_,b,_,⟨i,j,hij,hxy⟩,eq⟩ := (hg' _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨c,_,d,_,⟨k,l,hkl,hxz⟩,eq⟩ := (hg' _).mp hz
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := Bases.cell_injective (nat_inj (hij.trans hkl.symm))
    exact (he _).1 hxy hxz
  · intro y hy
    obtain ⟨A,ha,hya⟩ := ZFSet.mem_sUnion.mp hy
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp ha
    obtain ⟨j,hj⟩ := (he i).2 y hya
    exact ⟨Bases.cell i j,(hg' _).mpr
      ⟨_,nat_mem_omega _,y,hy,⟨i,j,rfl,hj⟩,rfl⟩⟩

end Idempotent_Ultrafilters.Universe
