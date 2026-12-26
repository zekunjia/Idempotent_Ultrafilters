module

public import Idempotent_Ultrafilters.UniversePaths
public import Idempotent_Ultrafilters.UniverseDiagonal

/-!
# Internal witnesses for labelled branches

A vertex can require specified digits of a real. No finiteness
restriction on the set of inspected digits is needed for absoluteness:
for an internal real the permitted edges form a definable graph.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

def Matches (C bits : V) (X : Set ℕ) (u : V) :=
  ∀ i : ℕ, ZFSet.pair u (nat i) ∈ C → (i ∈ X ↔ ZFSet.pair u (nat i) ∈ bits)

def Traces (W L C bits : V) (X : Set ℕ) (g : ℕ → V) :=
  ∀ n, g n ∈ W ∧ Matches C bits X (g n) ∧ ZFSet.pair (g n) (g (n+1)) ∈ L

variable {M : Set V} {W L C bits z : V} {X : Set ℕ}

theorem matches_def (h : TransitiveZF M) (hC : C ∈ M) (hb : bits ∈ M)
    {k : ℕ} {s : Env k → Set ℕ} {t : Env k → V} (hs : RealTerm M s) (ht : Term M t) :
    Definable M fun v => Matches C bits (s v) (t v) := by
  unfold Matches
  apply allNat h
  have i := (first M k).num h
  exact ((Term.param hC).relation ht.weaken i h).imp
    ((FilterTest.digit i hs.weaken).iff ((Term.param hb).relation ht.weaken i h))

theorem internal_trace (h : TransitiveZF M) (dc : DependentChoice M)
    (hw : W ∈ M) (hl : L ∈ M) (hC : C ∈ M) (hb : bits ∈ M) (hx : X ∈ reals M)
    (he : ∃ f, Traces W L C bits X f) :
    ∃ g, omegaGraph g ∈ M ∧ Traces W L C bits X g := by
  obtain ⟨f,hf⟩ := he
  have ht : RealTerm M (fun _ : Env 2 => X) := Term.param hx
  have hr := (matches_def h hC hb ht (first M 1)).and
    ((Term.param hl).relation (first M 1) (first M 0).weaken h)
  obtain ⟨g,hg,_,vertices,edges⟩ := internal_path_of_definable h dc hw
    (R := fun u v => Matches C bits X u ∧ ZFSet.pair u v ∈ L) hr
    (fun i => (hf i).1) (fun i => (hf i).2)
  exact ⟨g,hg,fun i => ⟨vertices i,edges i⟩⟩

/-- A bounded test for the entire graph. The second clause rules out
junk elements and the last clause enforces totality as well as the
vertex tests and the edges between consecutive stages. -/
def TraceRecord (W L C bits x z : V) :=
  Functional z ∧
  (∀ a ∈ z, ∃ n ∈ ZFSet.omega, ∃ u ∈ W, ZFSet.pair n u = a) ∧
  ∀ n ∈ ZFSet.omega, ∃ u ∈ W, ZFSet.pair n u ∈ z ∧
    (∀ i ∈ ZFSet.omega, ZFSet.pair u i ∈ C → (i ∈ x ↔ ZFSet.pair u i ∈ bits)) ∧
    ∀ v ∈ W, ZFSet.pair (insert n n) v ∈ z → ZFSet.pair u v ∈ L

theorem traceRecord_iff :
    TraceRecord W L C bits (real X) z ↔ ∃ g, z = omegaGraph g ∧ Traces W L C bits X g := by
  constructor
  · rintro ⟨fn,bound,total⟩
    choose g vertices graph match' edges using fun n => total _ (nat_mem_omega n)
    refine ⟨g,ZFSet.ext fun a => ?_,fun n => ⟨vertices n,?_,?_⟩⟩
    · rw [mem_omegaGraph]
      constructor
      · intro ha
        obtain ⟨b,hb,u,_,rfl⟩ := bound _ ha
        obtain ⟨n,rfl⟩ := mem_omega.mp hb
        exact ⟨n,congrArg _ (fn (graph n) ha)⟩
      · rintro ⟨n,rfl⟩
        exact graph n
    · exact fun i hi => mem_real.symm.trans (match' n _ (nat_mem_omega i) hi)
    · exact edges n _ (vertices (n+1)) (graph (n+1))
  · rintro ⟨g,rfl,hg⟩
    refine ⟨Diagonal.functional g,?_,?_⟩
    · intro a ha
      obtain ⟨n,rfl⟩ := mem_omegaGraph.mp ha
      exact ⟨_,nat_mem_omega n,_,(hg n).1,rfl⟩
    · intro b hb
      obtain ⟨n,rfl⟩ := mem_omega.mp hb
      refine ⟨g n,(hg n).1,by simp,?_,?_⟩
      · intro i hi hc
        obtain ⟨j,rfl⟩ := mem_omega.mp hi
        exact mem_real.trans ((hg n).2.1 _ hc)
      · intro v _ hv
        rw [← nat_succ,pair_mem_omegaGraph] at hv
        rw [← hv]
        exact (hg n).2.2

end Idempotent_Ultrafilters.Universe
