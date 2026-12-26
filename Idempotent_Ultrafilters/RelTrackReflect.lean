module

public import Idempotent_Ultrafilters.RamseyGeneric
public import Idempotent_Ultrafilters.UniversePaths
public import Idempotent_Ultrafilters.RawPath
public import Idempotent_Ultrafilters.UniverseArrays

/-!
# Reflection of compatible numerical tracks

Successive vertices consist of a level and an internal graph code.
Only the prefix below the earlier level has to agree. Reflection of
paths gives a coded sequence in the domain, from which taking the
shifted diagonal recovers a single internal track.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName Set

variable {M : Set V}

theorem reflect_track_exact (h : TransitiveZF M) (hc : InternalChoice M)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (d : ∀ {l : ℕ} {n : Env l → ℕ} {g : Env l → Set ℕ}, Number M n → RealTerm M g →
      Definable M fun v => Q (n v) (Recovery.decode (g v)))
    {z : ℕ → ℕ} (e : ∀ n, ∃ w : ℕ → ℕ, MapCode M w ∧ (∀ i < n, w i = z i) ∧ Q n w) :
    ∃ w, MapCode M w ∧ ∀ n, ∃ u : ℕ → ℕ, MapCode M u ∧ (∀ i < n, u i = w i) ∧ Q n u := by
  let R (x y : V) := ∃ n : ℕ, ∃ a ∈ reals M, ∃ b ∈ reals M,
    x = ZFSet.pair (nat n) (real a) ∧ y = ZFSet.pair (nat (n+1)) (real b) ∧
    Q n (Recovery.decode a) ∧ ∀ i < n, Recovery.decode a i = Recovery.decode b i
  have hd : Definable M fun v : Env 2 => R (v 0) (v 1) := by
    unfold R
    apply exNat h
    apply exReal h
    apply exReal h
    have n := ((first M 2).num h).lift.lift
    have a := ((first M 3).toReal h).weaken
    have b := (first M 4).toReal h
    apply ((first M 1).weaken.weaken.weaken.eq (n.pair a h)).and
    apply ((first M 0).weaken.weaken.weaken.weaken.eq ((Number.succ n h).pair b h)).and
    apply (d n a).and
    apply allNat h
    have i := (first M 5).num h
    exact ((i.mem n.lift).congr fun _ _ => nat_mem).imp
      (((Recovery.decode_term h a.weaken i).eq (Recovery.decode_term h b.weaken i)).congr
        fun _ _ => nat_inj.eq_iff)
  choose u hu eu qu using e
  obtain ⟨W,hw,hw'⟩ := Fusion.bound h h.infinity (reals_mem h)
  let f (n : ℕ) := ZFSet.pair (nat n) (real (codeGraph (u n)))
  have hf (n : ℕ) : f n ∈ W := hw' _ (nat_mem_omega n) _ (mem_family.mpr (numeric_real h (hu n)))
  have he (n : ℕ) : R (f n) (f (n+1)) := by
    refine ⟨n,_,numeric_real h (hu n),_,numeric_real h (hu (n+1)),rfl,rfl,?_⟩
    rw [Recovery.leftInverse,Recovery.leftInverse]
    exact ⟨qu n,fun i hi => (eu n i hi).trans (eu (n+1) i (Nat.lt_succ_of_lt hi)).symm⟩
  obtain ⟨s,hs,h0,_,edges⟩ := internal_path_of_definable h (hc.dependentChoice h) hw hd hf he
  choose level a ha b _ es et qa step using edges
  have link (n : ℕ) : level (n+1) = level n + 1 ∧ a (n+1) = b n := by
    obtain ⟨l,r⟩ := ZFSet.pair_inj.mp ((es (n+1)).symm.trans (et n))
    exact ⟨nat_inj l,real_inj r⟩
  have leq (n : ℕ) : level n = n := by
    induction n with
    | zero => exact nat_inj (ZFSet.pair_inj.mp ((es 0).symm.trans h0)).1
    | succ n ih => exact (link n).1.trans (congrArg Nat.succ ih)
  have g : omegaGraph (fun n => real (a n)) ∈ M := by
    rw [show s = (fun n => ZFSet.pair (nat (level n)) (real (a n))) from funext es] at hs
    exact (Site.Path.projections h hs).2
  let w (i : ℕ) := Recovery.decode (a (i+1)) i
  have hw : Unary M w := by
    intro l i hi
    exact Recovery.decode_term h (omegaReal h g (Number.succ hi h)) hi
  refine ⟨w,hw.graph_mem h,fun n => ⟨_,Recovery.map_code h (ha n),?_,by
    simpa only [leq] using qa n⟩⟩
  intro i hi
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hi ih =>
    rw [(link n).2,← step n i (by rwa [leq n])]
    exact ih

end Idempotent_Ultrafilters.Universe.Rel.Profile
