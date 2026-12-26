module

public import Idempotent_Ultrafilters.RawName
public import Idempotent_Ultrafilters.UniverseTransitive
public import Idempotent_Ultrafilters.UniverseLayers

/-!
# Set certificates for evaluating raw names

Given a set of enabled labels, a certificate is a simulation from
enabled edges to ordinary membership. Its restriction to the product
of a sufficiently large transitive container with itself is still a
simulation. This makes it possible to combine all the certified edges
below a node without choosing any particular witnesses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site.Valuation

open ForcingName Hierarchy

variable {N : Set V} {H a b : V} {k : ℕ} {x y c : Env k → V}

def Active (H a u : V) := ∃ p ∈ H, ZFSet.pair p u ∈ a

def Matches (N : Set V) (H : V) (R : V → V → Prop) (a b : V) :=
  (∀ u ∈ N, Active H a u → ∃ v ∈ b, R u v) ∧
  (∀ v ∈ b, ∃ u ∈ N, Active H a u ∧ R u v)

def Simulation (N : Set V) (H C : V) :=
  ∀ a ∈ N, ∀ b ∈ N, ZFSet.pair a b ∈ C →
    Matches N H (fun u v => ZFSet.pair u v ∈ C) a b

def Certified (N : Set V) (H a b : V) :=
  ∃ C ∈ N, ZFSet.pair a b ∈ C ∧ Simulation N H C

theorem active_def (h : TransitiveZF N) (hh : H ∈ N) (hx : Term N x) (hy : Term N y) :
    Definable N fun v => Active H (x v) (y v) := by
  unfold Active
  apply Tower.bex h (Term.param hh)
  exact hx.weaken.relation (first N k) hy.weaken h

theorem matches_def (h : TransitiveZF N) (hh : H ∈ N)
    (hc : Term N c) (hx : Term N x) (hy : Term N y) :
    Definable N fun v => Matches N H (fun u w => ZFSet.pair u w ∈ c v) (x v) (y v) := by
  unfold Matches
  apply Definable.and
  · apply allValue
    let u := first N k
    apply (active_def h hh hx.weaken u).imp
    apply Tower.bex h hy.weaken
    exact hc.weaken.weaken.relation u.weaken (first N (k+1)) h
  · apply Tower.ball h hy
    apply exValue
    let u := first N (k+1)
    exact (active_def h hh hx.weaken.weaken u).and
      (hc.weaken.weaken.relation u (first N k).weaken h)

theorem simulation_def (h : TransitiveZF N) (hh : H ∈ N) (hc : Term N c) :
    Definable N fun v => Simulation N H (c v) := by
  unfold Simulation
  apply allValue
  apply allValue
  let u := (first N k).weaken
  let w := first N (k+1)
  exact (hc.weaken.weaken.relation u w h).imp (matches_def h hh hc.weaken.weaken u w)

theorem certified_def (h : TransitiveZF N) (hh : H ∈ N) (hx : Term N x) (hy : Term N y) :
    Definable N fun v => Certified N H (x v) (y v) := by
  unfold Certified
  apply exValue
  let t := first N k
  exact (t.relation hx.weaken hy.weaken h).and (simulation_def h hh t)

theorem Matches.mono {R T : V → V → Prop} (hr : Matches N H R a b)
    (ht : ∀ u, Active H a u → ∀ v ∈ b, R u v → T u v) : Matches N H T a b := by
  constructor
  · intro u hu e
    obtain ⟨v,hv,r⟩ := hr.1 u hu e
    exact ⟨v,hv,ht u e v hv r⟩
  · intro v hv
    obtain ⟨u,hu,e,r⟩ := hr.2 v hv
    exact ⟨u,hu,e,ht u e v hv r⟩

theorem Certified.step (hc : Certified N H a b) (h : TransitiveZF N) :
    Matches N H (Certified N H) a b := by
  obtain ⟨C,hC,he,hs⟩ := hc
  obtain ⟨ha,hb⟩ := descend_pair h hC he
  exact (hs a ha b hb he).mono fun _ _ _ _ e => ⟨C,hC,e,hs⟩

theorem certify (h : TransitiveZF N) (hh : H ∈ N) (ha : a ∈ N) (hb : b ∈ N)
    (hr : Matches N H (Certified N H) a b) : Certified N H a b := by
  obtain ⟨A,hA,ha',hb',hdown⟩ := transitive_container h ha hb
  obtain ⟨B,hB,hprod⟩ := cross_mem h hA hA
  let R (u v : V) := (u = a ∧ v = b) ∨ Certified N H u v
  have hd : Definable N (fun e : Env 1 =>
      ∃ u ∈ A, ∃ v ∈ A, ZFSet.pair u v = e 0 ∧ R u v) := by
    apply Tower.bex h (Term.param hA)
    apply Tower.bex h (Term.param hA)
    let u := (first N 1).weaken
    let v := first N 2
    let z := (first N 0).weaken.weaken
    exact ((u.pair v h).eq z).and (((u.eq (Term.param ha)).and (v.eq (Term.param hb))).or
      (certified_def h hh u v))
  obtain ⟨C,hC,he⟩ := hd.separate h hB
  have graph (u v : V) : ZFSet.pair u v ∈ C ↔ u ∈ A ∧ v ∈ A ∧ R u v := by
    rw [he]
    constructor
    · rintro ⟨_,i,hi,j,hj,e,hs⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨hi,hj,hs⟩
    · rintro ⟨hu,hv,hs⟩
      exact ⟨(hprod _).mpr ⟨u,hu,v,hv,rfl⟩,u,hu,v,hv,rfl,hs⟩
  refine ⟨C,hC,(graph _ _).mpr ⟨ha',hb',Or.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro u _ v _ huv
  obtain ⟨hu,hv,hs⟩ := (graph _ _).mp huv
  have step : Matches N H (Certified N H) u v := by
    rcases hs with ⟨rfl,rfl⟩ | hc
    · exact hr
    · exact hc.step h
  apply step.mono
  rintro i ⟨p,_,hp⟩ j hj e
  have hpair := hdown u hu _ hp
  have hi : ({p,i} : V) ∈ A := hdown _ hpair _ (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (graph _ _).mpr ⟨hdown _ hi _ (ZFSet.mem_pair.mpr (Or.inr rfl)),
    hdown _ hv _ hj,Or.inr e⟩

end Idempotent_Ultrafilters.Universe.Site.Valuation
