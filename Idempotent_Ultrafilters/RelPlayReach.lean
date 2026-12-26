module

public import Idempotent_Ultrafilters.RelPlayPath

/-!
# Finitely branching runs of a coded selector

Time is part of the input and output of the selector. A run may
either use its selected move or stay at the current state. Reachability
is tested using internal runs only. Finiteness of each level follows
from the functional graph, without any internal enumeration of states.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Play

open ForcingName Set

variable {M : Set V} {A z c : V} {k : ℕ} {i : Env k → ℕ} {x y : Env k → V}

def Move (c : V) (i : ℕ) (a b : V) :=
  ZFSet.pair (ZFSet.pair (nat i) a) (ZFSet.pair (nat (i+1)) b) ∈ c

theorem move_def (h : TransitiveZF M) (hc : c ∈ M) : Rule M (Move c) :=
  fun hi hx hy => (Term.param hc).relation (hi.pair hx h) ((Number.succ hi h).pair hy h) h

def Run (A z c g : V) :=
  Functional g ∧ ZFSet.pair (nat 0) z ∈ g ∧ ∀ i : ℕ, ∃ a ∈ A, ∃ b ∈ A,
    ZFSet.pair (nat i) a ∈ g ∧ ZFSet.pair (nat (i+1)) b ∈ g ∧ (b = a ∨ Move c i a b)

def Reach (M : Set V) (A z c : V) (i : ℕ) (x : V) :=
  ∃ g ∈ M, Run A z c g ∧ ZFSet.pair (nat i) x ∈ g

theorem run_def (h : TransitiveZF M) (ha : A ∈ M) (hz : z ∈ M) (hc : c ∈ M)
    (hx : Term M x) : Definable M fun v => Run A z c (x v) := by
  unfold Run
  apply (functional_def h hx).and
  apply (hx.relation (Term.param (nat_mem_model h 0)) (Term.param hz) h).and
  apply allNat h
  apply Tower.bex h (Term.param ha)
  apply Tower.bex h (Term.param ha)
  have n := ((first M k).num h).lift.lift
  have a := (first M (k+1)).weaken
  have b := first M (k+2)
  have g := hx.weaken.weaken.weaken
  exact (g.relation n a h).and ((g.relation (Number.succ n h) b h).and
    ((b.eq a).or (move_def h hc n a b)))

theorem reach_def (h : TransitiveZF M) (ha : A ∈ M) (hz : z ∈ M) (hc : c ∈ M)
    (hi : Number M i) (hx : Term M x) :
    Definable M fun v => Reach M A z c (i v) (x v) := by
  unfold Reach
  apply Hierarchy.exValue
  have g := first M k
  exact (run_def h ha hz hc g).and (g.relation hi.lift hx.weaken h)

theorem reach_finite (M : Set V) (A z : V) (hc : Functional c) (n : ℕ) :
    {x | Reach M A z c n x}.Finite := by
  induction n with
  | zero =>
    apply (finite_singleton z).subset
    rintro x ⟨g,_,hr,hx⟩
    exact hr.1 hx hr.2.1
  | succ n ih =>
    let f (a b : V) := Move c n a b
    have uniq (a : V) : ∃ b, ∀ y, f a y → y = b := by
      by_cases e : ∃ b, f a b
      · obtain ⟨b,hb⟩ := e
        exact ⟨b,fun _ hy => (ZFSet.pair_inj.mp (hc hy hb)).2⟩
      · exact ⟨a,fun y hy => (e ⟨y,hy⟩).elim⟩
    choose step hs using uniq
    apply (ih.union (ih.image step)).subset
    rintro x ⟨g,hg,hr,hx⟩
    obtain ⟨a,_,b,_,pa,pb,e⟩ := hr.2.2 n
    have prev : Reach M A z c n a := ⟨g,hg,hr,pa⟩
    have eq := hr.1 hx pb
    rcases e with rfl|e
    · exact Or.inl (eq.symm ▸ prev)
    · exact Or.inr ⟨a,prev,(hs a b e).symm.trans eq.symm⟩

theorem reachable {s : ℕ → V} (hs : omegaGraph s ∈ M) (h0 : s 0 = z)
    (hm : ∀ i, s i ∈ A) (step : ∀ i, s (i+1) = s i ∨ Move c i (s i) (s (i+1)))
    (i : ℕ) : Reach M A z c i (s i) :=
  ⟨_,hs,⟨Diagonal.functional _,pair_mem_omegaGraph.mpr h0,fun j =>
    ⟨_,hm j,_,hm (j+1),pair_mem_omegaGraph.mpr rfl,pair_mem_omegaGraph.mpr rfl,step j⟩⟩,
    pair_mem_omegaGraph.mpr rfl⟩

end Idempotent_Ultrafilters.Universe.Rel.Play
