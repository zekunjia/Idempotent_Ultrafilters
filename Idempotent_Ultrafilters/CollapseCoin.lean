module

public import Idempotent_Ultrafilters.CollapseCoinBits
public import Idempotent_Ultrafilters.RawGather

/-!
# A uniform ground name for the collapse coin

A positive decision consists of a one and actual nonbinary assignments
at all earlier positions on that scan. Genericity supplies those finitely
many assignments together in one condition. The construction of the name
does not assume that the row contains either particular value.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName
open Block (entry)

variable {M : Set V} {K X : V} {G : Set (P K)}

namespace Coin

def Skips (X : V) (n j : ℕ) (c : V) :=
  ∀ k < j, ∃ y ∈ X, y ≠ nat 0 ∧ y ≠ nat 1 ∧ entry X (Bases.cell n k) y ∈ c

def Positive (X : V) (n : ℕ) (c : V) :=
  ∃ j : ℕ, entry X (Bases.cell n j) (nat 1) ∈ c ∧ Skips X n j c

theorem Skips.mono {c d : V} {n j : ℕ} (hs : Skips X n j c) (e : c ⊆ d) :
    Skips X n j d := by
  intro k hk
  obtain ⟨y,hy,h0,h1,he⟩ := hs k hk
  exact ⟨y,hy,h0,h1,e he⟩

theorem collect_skips (h : TransitiveZF M) (hk : K ∈ M) (hx : X ∈ K)
    (h1 : nat 1 ∈ X) (hg : (site h hk).GroundGeneric G) {n j : ℕ}
    (hs : ∀ k < j, ∀ v : Bool, ¬ Bit X G n k v) :
    ∃ p ∈ G, Skips X n j (decode K p).val := by
  induction j with
  | zero =>
    obtain ⟨p,hp⟩ := hg.1.inhabited
    exact ⟨p,hp,fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ j ih =>
    obtain ⟨p,hp,he⟩ := ih (fun k hlt => hs k (Nat.lt_succ_of_lt hlt))
    obtain ⟨q,hq,y,hy,hy'⟩ := total h hk hx h1 hg (Bases.cell n j)
    obtain ⟨r,hr,rp,rq⟩ := hg.1.common hp hq
    refine ⟨r,hr,fun k hlt => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with e|rfl
    · exact he.mono rp k e
    · refine ⟨y,hy,?_,?_,rq hy'⟩
      · rintro rfl
        exact hs _ hlt false ⟨q,hq,hy'⟩
      · rintro rfl
        exact hs _ hlt true ⟨q,hq,hy'⟩

theorem positive_iff (h : TransitiveZF M) (hk : K ∈ M) (hx : X ∈ K)
    (hg : (site h hk).GroundGeneric G) (n : ℕ) :
    n ∈ coin X G ↔ ∃ p ∈ G, Positive X n (decode K p).val := by
  constructor
  · rintro ⟨j,⟨q,hq,he⟩,hs⟩
    have hy : nat 1 ∈ X := value_in (decode K q) he
    obtain ⟨p,hp,hp'⟩ := collect_skips h hk hx hy hg hs
    obtain ⟨r,hr,rp,rq⟩ := hg.1.common hp hq
    exact ⟨r,hr,j,rq he,hp'.mono rp⟩
  · rintro ⟨p,hp,j,he,hs⟩
    refine ⟨j,⟨p,hp,he⟩,fun k hlt v hv => ?_⟩
    obtain ⟨y,_,h0,h1,hy⟩ := hs k hlt
    have eq : y = nat v.toNat := single hg.1 ⟨p,hp,hy⟩ hv
    cases v
    · exact h0 eq
    · exact h1 eq

theorem skips_def (h : TransitiveZF M) (hx : X ∈ M) {k : ℕ}
    {n j : Env k → ℕ} {c : Env k → V} (hn : Number M n) (hj : Number M j) (hc : Term M c) :
    Definable M (fun v => Skips X (n v) (j v) (c v)) := by
  unfold Skips
  apply allNat h
  let i := (first M k).num h
  apply ((i.mem hj.lift).congr fun _ _ => nat_mem).imp
  apply Tower.bex h (Term.param hx)
  let y := first M (k+1)
  exact (y.eq (Term.param (nat_mem_model h 0))).neg.and
    ((y.eq (Term.param (nat_mem_model h 1))).neg.and
      ((Block.entry_term h (Term.param hx) (numbered h hn.lift.lift i.lift) y).mem
        hc.weaken.weaken))

theorem positive_def (h : TransitiveZF M) (hx : X ∈ M) {k : ℕ}
    {n : Env k → ℕ} {c : Env k → V} (hn : Number M n) (hc : Term M c) :
    Definable M (fun v => Positive X (n v) (c v)) := by
  unfold Positive
  apply exNat h
  let j := (first M k).num h
  exact ((Block.entry_term h (Term.param hx) (numbered h hn.lift j)
    (Term.param (nat_mem_model h 1))).mem hc.weaken).and (skips_def h hx hn.lift j hc.weaken)

end Coin

theorem coin_name (h : TransitiveZF M) (hk : K ∈ M) {X : V} (hx : X ∈ K) :
    ∃ c ∈ M, ∀ G, (site h hk).GroundGeneric G → (site h hk).value G c = real (coin X G) := by
  let S := site h hk
  obtain ⟨A,ha,he⟩ := (S.standard_term h (first M 0)).image h h.infinity
  let R (p y : V) := ∃ n : ℕ, S.standard (nat n) = y ∧ Coin.Positive X n p
  have hr : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply exNat h
    have i := (first M 2).num h
    exact ((S.standard_term h i).eq (first M 0).weaken.weaken).and
      (Coin.positive_def h (h.transitive hk hx) i (first M 1).weaken)
  obtain ⟨c,hc,ec⟩ := relation_set h S.inside ha (R := R) hr
  refine ⟨c,hc,fun G hg => ?_⟩
  apply ZFSet.ext
  intro z
  rw [Site.mem_value,mem_real_iff]
  constructor
  · rintro ⟨p,hp,y,hy,eq⟩
    obtain ⟨b,_,u,_,⟨n,hn,hpos⟩,e⟩ := (ec _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    refine ⟨n,(Coin.positive_iff h hk hx hg n).mpr ⟨p,hp,hpos⟩,?_⟩
    exact (S.standard_value hg.1.inhabited _).symm.trans ((congrArg (S.value G) hn).trans eq)
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨p,hp,hpos⟩ := (Coin.positive_iff h hk hx hg n).mp hn
    have hy := (he _).mpr ⟨_,nat_mem_omega n,rfl⟩
    exact ⟨p,hp,_,(ec _).mpr ⟨_,S.point p,_,hy,⟨n,rfl,hpos⟩,rfl⟩,
      S.standard_value hg.1.inhabited _⟩

end Idempotent_Ultrafilters.Universe.Collapse
