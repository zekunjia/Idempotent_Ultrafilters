module

public import Idempotent_Ultrafilters.RelGenerated
public import Idempotent_Ultrafilters.UniverseSmall
public import Idempotent_Ultrafilters.UniverseFusion

/-!
# Coding the rules of the generated ultrafilter hierarchy

The premise set of a limit rule is exactly the range of its witnessing
sequence, not a selected list of proofs of its members. In particular,
repetitions of a premise are harmless.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel

open ForcingName Set

variable {M : Set V} {p : Mixed.Family} {k : ℕ} {x y g : Env k → V}

open FilterTest in
theorem isUF_def (h : TransitiveZF M) (hx : Term M x) :
    Definable M fun v => ∃ u, family u = x v ∧ IsUF M u := by
  apply ((code h hx).and ((FilterTest.univ h hx).and ((proper h hx).and
    ((upward h hx).and ((FilterTest.inter h hx).and (either h hx)))))).congr
  intro v hv
  have hm := hx.closed v hv
  have hs := FilterTest.subset h hm
  constructor
  · rintro ⟨he,hu,hp,hup,hi,hd⟩
    exact ⟨members (x v),he,he.symm ▸ hm,hs,hu,hp,
      fun a b e => hup _ (hs a) _ b a e,fun a b => hi _ (hs a) _ (hs b) a b,hd⟩
  · rintro ⟨u,he,hu⟩
    rw [← he,members_family]
    exact ⟨rfl,hu.univ,hu.empty,fun _ _ _ b e => hu.upward e b,
      fun _ _ _ _ => hu.inter,hu.either⟩

namespace GenCode

/-- The full graph and range of a sequence of set parameters. -/
def Rows (y g : V) := ∃ s : ℕ → V, y = ZFSet.range s ∧ g = omegaGraph s

theorem rows_def (h : TransitiveZF M) (hy : Term M y) (hg : Term M g) :
    Definable M fun v => Rows (y v) (g v) := by
  have d : Definable M fun v => Functional (g v) ∧
      (∀ i : ℕ, ∃ z ∈ y v, ZFSet.pair (nat i) z ∈ g v) ∧
      (∀ z ∈ y v, ∃ i : ℕ, ZFSet.pair (nat i) z ∈ g v) ∧
      ∀ a ∈ g v, ∃ i : ℕ, ∃ z ∈ y v, ZFSet.pair (nat i) z = a := by
    apply (functional_def h hg).and
    apply Definable.and
    · apply allNat h
      apply Tower.bex h hy.weaken
      exact hg.weaken.weaken.relation ((first M k).num h).lift (first M (k+1)) h
    apply Definable.and
    · apply Tower.ball h hy
      apply exNat h
      exact hg.weaken.weaken.relation ((first M (k+1)).num h) (first M k).weaken h
    apply Tower.ball h hg
    apply exNat h
    apply Tower.bex h hy.weaken.weaken
    exact ((((first M (k+1)).num h).lift).pair (first M (k+2)) h).eq
      (first M k).weaken.weaken
  apply d.congr
  intro v _
  constructor
  · rintro ⟨fn,tot,ran,dom⟩
    choose s hs es using tot
    refine ⟨s,?_,?_⟩
    · apply ZFSet.ext
      intro z
      rw [ZFSet.mem_range]
      constructor
      · intro hz
        obtain ⟨i,hi⟩ := ran z hz
        exact ⟨i,fn (es i) hi⟩
      · rintro ⟨i,rfl⟩
        exact hs i
    · apply ZFSet.ext
      intro a
      rw [mem_omegaGraph]
      constructor
      · intro ha
        obtain ⟨i,z,_,rfl⟩ := dom a ha
        exact ⟨i,congrArg (ZFSet.pair (nat i)) (fn (es i) ha)⟩
      · rintro ⟨i,rfl⟩
        exact es i
  · rintro ⟨s,hy',hg'⟩
    rw [hy',hg']
    refine ⟨Diagonal.functional s,fun i => ⟨s i,ZFSet.mem_range.mpr ⟨i,rfl⟩,by simp⟩,?_,?_⟩
    · intro z hz
      exact (ZFSet.mem_range.mp hz).imp fun _ e => pair_mem_omegaGraph.mpr e
    · intro a ha
      obtain ⟨i,rfl⟩ := mem_omegaGraph.mp ha
      exact ⟨i,s i,ZFSet.mem_range.mpr ⟨i,rfl⟩,rfl⟩

/-- The sequence's membership trace at an internal real. -/
def trace (y g : V) (A : Set ℕ) : Set ℕ :=
  {i | ∃ z ∈ y, ZFSet.pair (nat i) z ∈ g ∧ real A ∈ z}

theorem trace_term (h : TransitiveZF M) (hy : Term M y) (hg : Term M g)
    {a : Env k → Set ℕ} (ha : RealTerm M a) :
    RealTerm M fun v => trace (y v) (g v) (a v) := by
  apply realAbstraction h (fun v i => ∃ z ∈ y v, ZFSet.pair (nat i) z ∈ g v ∧ real (a v) ∈ z)
  apply Tower.bex h hy.weaken
  have z := first M (k+1)
  exact (hg.weaken.weaken.relation ((first M k).num h).lift z h).and (ha.weaken.weaken.mem z)

theorem trace_range (s : ℕ → V) (A : Set ℕ) :
    trace (ZFSet.range s) (omegaGraph s) A = {i | real A ∈ s i} := by
  ext i
  constructor
  · rintro ⟨z,_,e,hz⟩
    change real A ∈ s i
    rwa [pair_mem_omegaGraph.mp e]
  · exact fun hi => ⟨s i,ZFSet.mem_range.mpr ⟨i,rfl⟩,by simp,hi⟩

def Rule (M : Set V) (p : Mixed.Family) (x y : V) :=
  (∃ u, family u = x ∧ IsUF M u) ∧
    ((y = ∅ ∧ ¬∃ u, family u = x ∧ Mixed.FreeOn (reals M) u) ∨
      ∃ g ∈ M, Rows y g ∧ ∀ A ∈ reals M, real A ∈ x ↔ trace y g A ∈ p)

theorem rule_def (h : TransitiveZF M) (wp : family p ∈ M) (hx : Term M x) (hy : Term M y) :
    Definable M fun v => Rule M p (x v) (y v) := by
  unfold Rule
  apply (isUF_def h hx).and
  apply ((hy.eq (Term.param h.empty)).and (freeOn h hx).neg).or
  apply Hierarchy.exValue
  apply (rows_def h hy.weaken (first M k)).and
  apply FilterTest.forallReal h
  have a := (first M (k+1)).toReal h
  have t := trace_term h hy.weaken.weaken (first M k).weaken a
  exact (a.mem hx.weaken.weaken).iff ((t.mem (Term.param wp)).congr fun _ _ => mem_family)

end GenCode

end Idempotent_Ultrafilters.Universe.Rel
