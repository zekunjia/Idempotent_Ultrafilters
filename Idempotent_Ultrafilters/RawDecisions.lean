module

public import Idempotent_Ultrafilters.RawGeneric

/-!
# Reading a name with values in a ground set

A positive decision is a forced equality with a constant name. Two
compatible decisions agree by structural induction, without assuming
that the model admits generics through every condition.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)
  {u W z x y : V} {p q r : P} {G : Set P}

def Decides (u W : V) (p : P) (z : V) := z ∈ W ∧ S.equal p u (S.standard z)

theorem decision_set (h : TransitiveZF M) (hu : u ∈ M) (hw : W ∈ M) :
    ∃ D ∈ M, ∀ p z, ZFSet.pair (S.code p) z ∈ D ↔ S.Decides u W p z := by
  obtain ⟨D,hd,ed⟩ := relation_set h S.inside hw
    (R := fun a b => S.certified a u (S.standard b))
    (S.certified_def h (first M 1) (Term.param hu) (S.standard_term h (first M 0).weaken))
  refine ⟨D,hd,fun p z => ?_⟩
  rw [ed]
  constructor
  · rintro ⟨a,_,b,hb,hf,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact ⟨hb,S.sound h hu (S.standard_mem h (h.transitive hw hb)) p hf⟩
  · rintro ⟨hz,hf⟩
    exact ⟨_,S.point p,_,hz,S.complete h hu (S.standard_mem h (h.transitive hw hz)) p hf,rfl⟩

theorem decision_mono (le : q ≤ p) (d : S.Decides u W p z) : S.Decides u W q z :=
  ⟨d.1,Assertion.stronger _ le d.2⟩

theorem decision_dense (u W : V) :
    Dense {p : P | (∃ z, S.Decides u W p z) ∨
      ((S.unpack u).membership (S.unpack (S.standard W))).neg.forces p} := by
  intro p
  by_cases e : ∃ q ≤ p, ((S.unpack u).membership (S.unpack (S.standard W))).forces q
  · obtain ⟨q,le,hq⟩ := e
    rw [S.unpack_eq (S.standard W),Name.forces_member] at hq
    obtain ⟨r,lr,j,_,hj⟩ := hq q le_rfl
    obtain ⟨_,z,hz,ez⟩ := (S.mem_standard W _).mp (S.edge j)
    refine ⟨r,Or.inl ⟨z,hz,?_⟩,lr.trans le⟩
    rw [(ZFSet.pair_inj.mp ez).2]
    exact hj
  · exact ⟨p,Or.inr (Assertion.forces_neg.mpr fun q l hq => e ⟨q,l,hq⟩),le_rfl⟩

theorem standard_unique (u : V) (hx : S.equal p u (S.standard x))
    (hy : S.equal p u (S.standard y)) : x = y := by
  induction u using wf.induction generalizing x y p with
  | h u ih =>
    have sub {a b : V} (ha : S.equal p u (S.standard a))
        (hb : S.equal p u (S.standard b)) : a ⊆ b := by
      intro v hv
      obtain ⟨j,hp,hj⟩ := S.get ((S.mem_standard a _).mpr ⟨p,v,hv,rfl⟩)
      obtain ⟨q,le,i,li,hi⟩ := ((S.equal_iff _ _ _).mp ha).2 j p le_rfl hp.ge
      obtain ⟨r,lr,k,_,hk⟩ := ((S.equal_iff _ _ _).mp hb).1 i q le li
      obtain ⟨_,w,hw,ew⟩ := (S.mem_standard b _).mp (S.edge k)
      rw [hj] at hi
      rw [← (ZFSet.pair_inj.mp ew).2] at hk
      have eq : v = w := ih (S.target i) (S.descending i) (Assertion.stronger _ lr hi) hk
      exact eq.symm ▸ hw
    exact ZFSet.ext fun _ => ⟨fun e => sub hx hy e,fun e => sub hy hx e⟩

theorem decision_unique (hp : r ≤ p) (hq : r ≤ q)
    (a : S.Decides u W p x) (b : S.Decides u W q y) : x = y :=
  S.standard_unique u (S.decision_mono hp a).2 (S.decision_mono hq b).2

theorem decision_truth (h : TransitiveZF M) (hu : u ∈ M) (hw : W ∈ M)
    (hg : S.GroundGeneric G) (hz : z ∈ W) :
    S.value G u = z ↔ ∃ p ∈ G, S.Decides u W p z := by
  let a : Env 2 := Fin.cons u (fun _ : Fin 1 => S.standard z)
  have ha : ∀ i, a i ∈ M := Definable.cons_mem hu
    (fun _ => S.standard_mem h (h.transitive hw hz))
  have t := S.truth h hg (.eq 0 (Fin.succ 0)) ha
  change S.value G u = S.value G (S.standard z) ↔
    ∃ p ∈ G, S.certified (S.code p) u (S.standard z) at t
  rw [S.standard_value hg.1.inhabited] at t
  exact t.trans (exists_congr fun p => and_congr_right fun _ =>
    ((S.atoms h).eq p u hu _ (S.standard_mem h (h.transitive hw hz))).trans
      (and_iff_right hz).symm)

end Idempotent_Ultrafilters.Universe.Site
