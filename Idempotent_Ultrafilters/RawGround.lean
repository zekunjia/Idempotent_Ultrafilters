module

public import Idempotent_Ultrafilters.RawSite
public import Idempotent_Ultrafilters.UniverseTransitive
public import Idempotent_Ultrafilters.UniverseLayers

/-!
# Internal ground names

An ordinary set is encoded by labelling each of its elements, recursively,
with all conditions. The code is specified by a two-way simulation between
ordinary membership and labelled membership. A simulation is a set inside
the model, so quantifying over certificates is a first-order test.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName Hierarchy

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

/-- A constant name; it requires no largest condition. -/
noncomputable def standard (x : V) : V :=
  ZFSet.mem_wf.fix (C := fun _ => V)
    (fun a next => ZFSet.range (fun i : P × a =>
      ZFSet.pair (S.code i.1) (next i.2.val i.2.property))) x

theorem mem_standard (x z : V) :
    z ∈ S.standard x ↔ ∃ p : P, ∃ y ∈ x, ZFSet.pair (S.code p) (S.standard y) = z := by
  rw [standard,WellFounded.fix_eq,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨p,y,hy⟩,he⟩
    exact ⟨p,y,hy,he⟩
  · rintro ⟨p,y,hy,he⟩
    exact ⟨⟨p,y,hy⟩,he⟩

/-- Each child must be represented at every condition, and each element
of the code must come from such a representation. -/
def Matches (r : V → V → Prop) (x y : V) : Prop :=
  (∀ p ∈ S.carrier, ∀ u ∈ x, ∃ v ∈ M, r u v ∧ ZFSet.pair p v ∈ y) ∧
  (∀ z ∈ y, ∃ p ∈ S.carrier, ∃ u ∈ x, ∃ v ∈ M, r u v ∧ ZFSet.pair p v = z)

def Simulation (C : V) :=
  ∀ x ∈ M, ∀ y ∈ M, ZFSet.pair x y ∈ C →
    S.Matches (fun u v => ZFSet.pair u v ∈ C) x y

def Certified (x y : V) :=
  ∃ C ∈ M, ZFSet.pair x y ∈ C ∧ S.Simulation C

variable {k : ℕ} {x y c : Env k → V}

theorem matches_def (h : TransitiveZF M) (hc : Term M c) (hx : Term M x) (hy : Term M y) :
    Definable M (fun e => S.Matches (fun u v => ZFSet.pair u v ∈ c e) (x e) (y e)) := by
  unfold Matches
  apply Definable.and
  · apply Tower.ball h (Term.param S.inside)
    apply Tower.ball h hx.weaken
    apply exValue
    let p := (first M k).weaken.weaken
    let u := (first M (k+1)).weaken
    let v := first M (k+2)
    exact (hc.weaken.weaken.weaken.relation u v h).and (hy.weaken.weaken.weaken.relation p v h)
  · apply Tower.ball h hy
    apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h hx.weaken.weaken
    apply exValue
    let z := (first M k).weaken.weaken.weaken
    let p := (first M (k+1)).weaken.weaken
    let u := (first M (k+2)).weaken
    let v := first M (k+3)
    exact (hc.weaken.weaken.weaken.weaken.relation u v h).and ((p.pair v h).eq z)

theorem simulation_def (h : TransitiveZF M) (hc : Term M c) :
    Definable M (fun e => S.Simulation (c e)) := by
  unfold Simulation
  apply allValue
  apply allValue
  let a := (first M k).weaken
  let b := first M (k+1)
  exact (hc.weaken.weaken.relation a b h).imp (S.matches_def h hc.weaken.weaken a b)

theorem standard_certified_def (h : TransitiveZF M) (hx : Term M x) (hy : Term M y) :
    Definable M (fun e => S.Certified (x e) (y e)) := by
  unfold Certified
  apply exValue
  let g := first M k
  exact (g.relation hx.weaken hy.weaken h).and (S.simulation_def h g)

variable {a b : V}

theorem matches_mono {r t : V → V → Prop} (hr : S.Matches r a b)
    (hm : ∀ u ∈ a, ∀ v ∈ M, ∀ p ∈ S.carrier, ZFSet.pair p v ∈ b → r u v → t u v) :
    S.Matches t a b := by
  constructor
  · intro p hp u hu
    obtain ⟨v,hv,e,hpv⟩ := hr.1 p hp u hu
    exact ⟨v,hv,hm u hu v hv p hp hpv e,hpv⟩
  · intro z hz
    obtain ⟨p,hp,u,hu,v,hv,e,rfl⟩ := hr.2 z hz
    exact ⟨p,hp,u,hu,v,hv,hm u hu v hv p hp hz e,rfl⟩

theorem certified_step (h : TransitiveZF M) (hc : S.Certified a b) :
    S.Matches S.Certified a b := by
  obtain ⟨C,hC,he,hs⟩ := hc
  obtain ⟨ha,hb⟩ := descend_pair h hC he
  exact S.matches_mono (hs a ha b hb he) fun _ _ _ _ _ _ _ hv => ⟨C,hC,hv,hs⟩

/-- Membership induction establishes correctness without a functionality
assumption on the certificate. -/
theorem certified_eq (h : TransitiveZF M) (hc : S.Certified a b) : b = S.standard a := by
  induction a using ZFSet.inductionOn generalizing b with
  | h a ih =>
    have hr := S.certified_step h hc
    apply ZFSet.ext
    intro z
    rw [mem_standard]
    constructor
    · intro hz
      obtain ⟨p,hp,u,hu,v,_,e,rfl⟩ := hr.2 z hz
      obtain ⟨q,rfl⟩ := (S.elements _).mp hp
      exact ⟨q,u,hu,congrArg (ZFSet.pair (S.code q)) (ih u hu e).symm⟩
    · rintro ⟨p,u,hu,rfl⟩
      obtain ⟨v,_,e,hv⟩ := hr.1 _ (S.point p) u hu
      rwa [← ih u hu e]

/-- Restrict all previously certified pairs to one transitive container,
and adjoin the root. This avoids making a simultaneous choice of child
certificates. -/
theorem certify (h : TransitiveZF M) (ha : a ∈ M) (hb : b ∈ M)
    (hr : S.Matches S.Certified a b) : S.Certified a b := by
  obtain ⟨A,hA,ha',hb',ht⟩ := transitive_container h ha hb
  obtain ⟨B,hB,hcross⟩ := cross_mem h hA hA
  let R (u v : V) := (u = a ∧ v = b) ∨ S.Certified u v
  have hd : Definable M (fun e : Env 1 =>
      ∃ u ∈ A, ∃ v ∈ A, ZFSet.pair u v = e 0 ∧ R u v) := by
    apply Tower.bex h (Term.param hA)
    apply Tower.bex h (Term.param hA)
    let u := (first M 1).weaken
    let v := first M 2
    let z := (first M 0).weaken.weaken
    exact ((u.pair v h).eq z).and (((u.eq (Term.param ha)).and (v.eq (Term.param hb))).or
      (S.standard_certified_def h u v))
  obtain ⟨C,hC,he⟩ := hd.separate h hB
  have pair (u v : V) : ZFSet.pair u v ∈ C ↔ u ∈ A ∧ v ∈ A ∧ R u v := by
    rw [he]
    constructor
    · rintro ⟨_,i,hi,j,hj,e,hs⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨hi,hj,hs⟩
    · rintro ⟨hu,hv,hs⟩
      exact ⟨(hcross _).mpr ⟨u,hu,v,hv,rfl⟩,u,hu,v,hv,rfl,hs⟩
  refine ⟨C,hC,(pair _ _).mpr ⟨ha',hb',Or.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro u _ v _ huv
  obtain ⟨hu,hv,hs⟩ := (pair _ _).mp huv
  have step : S.Matches S.Certified u v := by
    rcases hs with ⟨rfl,rfl⟩ | hc
    · exact hr
    · exact S.certified_step h hc
  apply S.matches_mono step
  intro i hi j _ p _ hp he'
  have hpair := ht v hv _ hp
  have hj : ({p,j} : V) ∈ A := ht _ hpair _ (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact (pair _ _).mpr ⟨ht _ hu _ hi,ht _ hj _ (ZFSet.mem_pair.mpr (Or.inr rfl)),Or.inr he'⟩

/-- Replacement on certified children suffices to form the new code.
The Cartesian product supplies all condition labels, including the
case when the order is empty. -/
theorem standard_certified (h : TransitiveZF M) (ha : a ∈ M) :
    S.standard a ∈ M ∧ S.Certified a (S.standard a) := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    have child (u : V) (hu : u ∈ a) := ih u hu (h.transitive ha hu)
    have hu (u : V) (hu : u ∈ a) : ∃! v, v ∈ M ∧ S.Certified u v :=
      ⟨_,child u hu,fun _ hv => S.certified_eq h hv.2⟩
    have hd := S.standard_certified_def h (first M 0).weaken (first M 1)
    obtain ⟨B,hB,himage⟩ := hd.replace h ha hu
    have image (v : V) : v ∈ B ↔ ∃ u ∈ a, S.standard u = v := by
      rw [himage]
      constructor
      · rintro ⟨_,u,hua,he⟩
        exact ⟨u,hua,(S.certified_eq h he).symm⟩
      · rintro ⟨u,hua,rfl⟩
        exact ⟨(child u hua).1,u,hua,(child u hua).2⟩
    obtain ⟨C,hC,hprod⟩ := cross_mem h S.inside hB
    have eq : C = S.standard a := by
      apply ZFSet.ext
      intro z
      rw [hprod,mem_standard]
      constructor
      · rintro ⟨p,hp,v,hv,rfl⟩
        obtain ⟨q,rfl⟩ := (S.elements _).mp hp
        obtain ⟨u,hua,rfl⟩ := (image _).mp hv
        exact ⟨q,u,hua,rfl⟩
      · rintro ⟨q,u,hua,rfl⟩
        exact ⟨_,S.point q,_,(image _).mpr ⟨u,hua,rfl⟩,rfl⟩
    subst C
    refine ⟨hC,S.certify h ha hC ⟨?_,?_⟩⟩
    · intro p hp u hua
      obtain ⟨q,rfl⟩ := (S.elements _).mp hp
      exact ⟨_,(child _ hua).1,(child _ hua).2,(S.mem_standard _ _).mpr ⟨q,u,hua,rfl⟩⟩
    · intro z hz
      obtain ⟨q,u,hua,rfl⟩ := (S.mem_standard _ _).mp hz
      exact ⟨_,S.point q,u,hua,_,(child _ hua).1,(child _ hua).2,rfl⟩

theorem standard_mem (h : TransitiveZF M) {x : V} (hx : x ∈ M) :
    S.standard x ∈ M := (S.standard_certified h hx).1

theorem standard_term (h : TransitiveZF M) (hx : Term M x) :
    Term M (fun v => S.standard (x v)) := by
  apply Term.of_graph fun v hv => S.standard_mem h (hx.closed v hv)
  apply (S.standard_certified_def h hx.weaken (first M k)).congr
  intro v hv
  have hm := hx.closed (drop v) (fun i => hv i.succ)
  exact ⟨fun hc => S.certified_eq h hc,fun e => e.symm ▸ (S.standard_certified h hm).2⟩

end Idempotent_Ultrafilters.Universe.Site
