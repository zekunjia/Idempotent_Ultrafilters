module

public import Idempotent_Ultrafilters.UniverseCollection
public import Idempotent_Ultrafilters.UniverseZorn

/-!
# Internal definitions of inductively generated classes

A rule for a conclusion x has a set y of premises. A certificate relates
conclusions to tags, with each premise admitting a tag belonging to the
tag of its conclusion. This makes certificates sound by set induction.
To combine premise certificates we collect a bound on all needed
witnesses and then take the union of the valid ones within that bound.
No internal sequence of choices is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName

inductive Derivable (M : Set V) (R : V → V → Prop) : V → Prop where
  | derive {x y : V} : x ∈ M → y ∈ M → R x y →
      (∀ z ∈ y, Derivable M R z) → Derivable M R x

variable {M : Set V} {R : V → V → Prop} {x y D : V}

theorem Derivable.mem (hx : Derivable M R x) : x ∈ M := by
  cases hx with
  | derive hx _ _ _ => exact hx

namespace Derivable

def Certificate (M : Set V) (R : V → V → Prop) (C : V) :=
  ∀ x ∈ M, ∀ t ∈ M, ZFSet.pair x t ∈ C →
    ∃ y ∈ M, R x y ∧ ∀ z ∈ y, ∃ s ∈ t, ZFSet.pair z s ∈ C

def Covers (M : Set V) (R : V → V → Prop) (x C : V) :=
  Certificate M R C ∧ ∃ t ∈ M, ZFSet.pair x t ∈ C

theorem certificate_def (h : TransitiveZF M)
    (hr : Definable M (fun v : Env 2 => R (v 0) (v 1)))
    {k : ℕ} {c : Env k → V} (hc : Term M c) :
    Definable M fun v => Certificate M R (c v) := by
  unfold Certificate
  apply Hierarchy.allValue
  apply Hierarchy.allValue
  have ht := first M (k+1)
  apply (hc.weaken.weaken.relation (first M k).weaken ht h).imp
  apply Hierarchy.exValue
  apply (hr.reindex (Fin.cons (2 : Fin (k+3)) (fun _ : Fin 1 => 0))).and
  apply Tower.ball h (first M (k+2))
  apply Tower.bex h ht.weaken.weaken
  exact hc.weaken.weaken.weaken.weaken.weaken.relation
    (first M (k+3)).weaken (first M (k+4)) h

theorem covers_def (h : TransitiveZF M)
    (hr : Definable M (fun v : Env 2 => R (v 0) (v 1)))
    {k : ℕ} {a c : Env k → V} (ha : Term M a) (hc : Term M c) :
    Definable M fun v => Covers M R (a v) (c v) := by
  unfold Covers
  apply (certificate_def h hr hc).and
  apply Hierarchy.exValue
  exact hc.weaken.relation ha.weaken (first M k) h

theorem sound (h : TransitiveZF M) (hx : x ∈ M) {C : V} (cov : Covers M R x C) :
    Derivable M R x := by
  obtain ⟨cert,t,ht,edge⟩ := cov
  induction t using ZFSet.inductionOn generalizing x with
  | h t ih =>
    obtain ⟨y,hy,r,children⟩ := cert x hx t ht edge
    apply derive hx hy r
    intro z hz
    obtain ⟨s,hs,child⟩ := children z hz
    exact ih s hs (h.transitive hy hz) (h.transitive ht hs) child

theorem covers (hx : Derivable M R x) (h : TransitiveZF M)
    (hr : Definable M (fun v : Env 2 => R (v 0) (v 1))) :
    ∃ C ∈ M, Covers M R x C := by
  induction hx with
  | @derive x y hx hy r _ ih =>
    obtain ⟨B,hb,bound⟩ := collect h
      (R := Covers M R) (covers_def h hr (first M 0).weaken (first M 1)) hy ih
    obtain ⟨F,hf,ef⟩ := (certificate_def h hr (first M 0)).separate h hb
    let U := ZFSet.sUnion F
    let T := ZFSet.sUnion (ZFSet.sUnion U)
    have hu : U ∈ M := h.unions _ hf
    have ht : T ∈ M := h.unions _ (h.unions _ hu)
    refine ⟨_,insert_mem h (ordered_mem h hx ht) hu,?_,T,ht,ZFSet.mem_insert _ _⟩
    intro a ha t htm e
    rcases ZFSet.mem_insert_iff.mp e with e|e
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      refine ⟨y,hy,r,?_⟩
      intro z hz
      obtain ⟨C,hc,cert,s,_,child⟩ := bound z hz
      have edge : ZFSet.pair z s ∈ U :=
        ZFSet.mem_sUnion.mpr ⟨C,(ef _).mpr ⟨hc,cert⟩,child⟩
      have hs : s ∈ T := ZFSet.mem_sUnion.mpr ⟨{z,s},ZFSet.mem_sUnion.mpr
        ⟨_,edge,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,ZFSet.mem_pair.mpr (Or.inr rfl)⟩
      exact ⟨s,hs,ZFSet.mem_insert_of_mem _ edge⟩
    · obtain ⟨C,hc,edge⟩ := ZFSet.mem_sUnion.mp e
      obtain ⟨b,hm,rb,child⟩ := ((ef C).mp hc).2 a ha t htm edge
      refine ⟨b,hm,rb,?_⟩
      intro z hz
      obtain ⟨s,hs,es⟩ := child z hz
      exact ⟨s,hs,ZFSet.mem_insert_of_mem _ (ZFSet.mem_sUnion.mpr ⟨C,hc,es⟩)⟩

end Derivable

theorem derivable_def (h : TransitiveZF M)
    (hr : Definable M (fun v : Env 2 => R (v 0) (v 1)))
    {k : ℕ} {x : Env k → V} (hx : Term M x) :
    Definable M fun v => Derivable M R (x v) := by
  have d : Definable M fun v => ∃ C ∈ M, Derivable.Covers M R (x v) C := by
    apply Hierarchy.exValue
    exact Derivable.covers_def h hr hx.weaken (first M k)
  exact d.congr fun v hv =>
    ⟨fun ⟨_,_,c⟩ => Derivable.sound h (hx.closed v hv) c,fun e => e.covers h hr⟩

theorem derivable_set (h : TransitiveZF M)
    (hr : Definable M (fun v : Env 2 => R (v 0) (v 1))) (hd : D ∈ M) :
    ∃ E ∈ M, ∀ x, x ∈ E ↔ x ∈ D ∧ Derivable M R x :=
  (derivable_def h hr (first M 0)).separate h hd

end Idempotent_Ultrafilters.Universe.Rel
