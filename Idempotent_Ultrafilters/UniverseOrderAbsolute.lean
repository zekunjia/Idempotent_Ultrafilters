module

public import Idempotent_Ultrafilters.UniverseCover
public import Idempotent_Ultrafilters.UniverseCollection

/-! # Upward absoluteness of internal well-orders

A certificate assigns possible set values to indices. Every strict
predecessor of a certified index must admit a certificate value belonging
to its current value. The assignments need not be single-valued. This
allows certificates to be joined by union, and membership induction
then applies even to subsets outside the original universe.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V} {W L : V}

namespace IndexOrder

def Earlier (L u x : V) := ZFSet.pair u x ∈ L ∧ u ≠ x

def Certificate (M : Set V) (W L C : V) :=
  ∀ x ∈ W, ∀ y ∈ M, ZFSet.pair x y ∈ C →
    ∀ u ∈ W, Earlier L u x → ∃ v ∈ y, ZFSet.pair u v ∈ C

def Covers (M : Set V) (W L x C : V) :=
  Certificate M W L C ∧ ∃ y ∈ M, ZFSet.pair x y ∈ C

def Ranked (M : Set V) (W L x : V) := ∃ C ∈ M, Covers M W L x C

variable {k : ℕ} {c x y : Env k → V}

theorem earlier_def (h : TransitiveZF M) (hl : L ∈ M) (hx : Term M x) (hy : Term M y) :
    Definable M (fun v => Earlier L (x v) (y v)) :=
  ((Term.param hl).relation hx hy h).and (hx.eq hy).neg

theorem certificate_def (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M)
    (hc : Term M c) : Definable M (fun e => Certificate M W L (c e)) := by
  unfold Certificate
  apply Tower.ball h (Term.param hw)
  apply Hierarchy.allValue
  let a := (first M k).weaken
  let b := first M (k+1)
  apply (hc.weaken.weaken.relation a b h).imp
  apply Tower.ball h (Term.param hw)
  let u := first M (k+2)
  apply (earlier_def h hl u a.weaken).imp
  apply Tower.bex h b.weaken
  exact hc.weaken.weaken.weaken.weaken.relation u.weaken (first M (k+3)) h

theorem covers_def (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M)
    (hx : Term M x) (hc : Term M c) :
    Definable M (fun e => Covers M W L (x e) (c e)) := by
  unfold Covers
  apply (certificate_def h hw hl hc).and
  apply Hierarchy.exValue
  exact hc.weaken.relation hx.weaken (first M k) h

theorem ranked_def (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M)
    (hx : Term M x) : Definable M (fun e => Ranked M W L (x e)) := by
  unfold Ranked
  apply Hierarchy.exValue
  exact covers_def h hw hl hx.weaken (first M k)

variable {C B a : V}

theorem join (hc : ∀ D ∈ B, Certificate M W L D) :
    Certificate M W L (ZFSet.sUnion B) := by
  intro x hx y hy he u hu hu'
  obtain ⟨D,hd,hxy⟩ := ZFSet.mem_sUnion.mp he
  obtain ⟨v,hv,he'⟩ := hc D hd x hx y hy hxy u hu hu'
  exact ⟨v,hv,ZFSet.mem_sUnion.mpr ⟨D,hd,he'⟩⟩

/-- Add a new value large enough to contain at least one label for
each predecessor, with no need to select one for each simultaneously. -/
theorem extend (h : TransitiveZF M) (ha : a ∈ M) (hc : C ∈ M)
    (hc' : Certificate M W L C)
    (hp : ∀ u ∈ W, Earlier L u a → ∃ v, ZFSet.pair u v ∈ C) :
    Ranked M W L a := by
  let Y := ZFSet.sUnion (ZFSet.sUnion C)
  have hy : Y ∈ M := h.unions _ (h.unions _ hc)
  refine ⟨_,insert_mem h (ordered_mem h ha hy) hc,?_,Y,hy,ZFSet.mem_insert _ _⟩
  intro x hx y hy' he u hu hu'
  rcases ZFSet.mem_insert_iff.mp he with he|he
  · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    obtain ⟨v,hv⟩ := hp u hu hu'
    have hv' : v ∈ Y := ZFSet.mem_sUnion.mpr ⟨{u,v},ZFSet.mem_sUnion.mpr
      ⟨_,hv,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,ZFSet.mem_pair.mpr (Or.inr rfl)⟩
    exact ⟨v,hv',ZFSet.mem_insert_of_mem _ hv⟩
  · obtain ⟨v,hv,he'⟩ := hc' x hx y hy' he u hu hu'
    exact ⟨v,hv,ZFSet.mem_insert_of_mem _ he'⟩

theorem ranked_step (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M) (ha : a ∈ W)
    (hp : ∀ u ∈ W, Earlier L u a → Ranked M W L u) :
    Ranked M W L a := by
  have ham := h.transitive hw ha
  obtain ⟨A,hA,he⟩ := (earlier_def h hl (first M 0) (Term.param ham)).separate h hw
  have available (x) (hx : x ∈ A) : ∃ C ∈ M, Covers M W L x C :=
    hp x ((he x).mp hx).1 ((he x).mp hx).2
  obtain ⟨D,hd,hd'⟩ := collect h
    (covers_def h hw hl (first M 0).weaken (first M 1)) hA available
  obtain ⟨F,hf,hF⟩ := (certificate_def h hw hl (first M 0)).separate h hd
  have hvalid (C) (hc : C ∈ F) : Certificate M W L C := ((hF C).mp hc).2
  apply extend h ham (h.unions _ hf) (join hvalid)
  intro u hu hu'
  obtain ⟨C,hc,hc',v,_,hv⟩ := hd' u ((he u).mpr ⟨hu,hu'⟩)
  exact ⟨v,ZFSet.mem_sUnion.mpr ⟨C,(hF C).mpr ⟨hc,hc'⟩,hv⟩⟩

/-- The bad indices form an internal subset. Its least element, if one
existed, could be ranked by collecting certificates for its predecessors. -/
theorem ranked (ho : IndexOrder M W L) (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M)
    (ha : a ∈ W) : Ranked M W L a := by
  by_contra hn
  obtain ⟨D,hd,he⟩ := (ranked_def h hw hl (first M 0)).neg.separate h hw
  obtain ⟨x,hx,hmin⟩ := ho.least D hd (fun _ hx => ((he _).mp hx).1)
    ⟨a,(he a).mpr ⟨ha,hn⟩⟩
  obtain ⟨hxw,hbad⟩ := (he x).mp hx
  apply hbad
  apply ranked_step h hw hl hxw
  intro u hu hu'
  by_contra hfail
  have hxu := hmin u ((he u).mpr ⟨hu,hfail⟩)
  exact hu'.2 (ho.antisymm _ hu _ hxw hu'.1 hxu)

theorem comparable (ho : IndexOrder M W L) (h : TransitiveZF M) (hw : W ∈ M)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W) :
    ZFSet.pair u v ∈ L ∨ ZFSet.pair v u ∈ L := by
  have sub : ({u,v} : V) ⊆ W := by
    intro x hx
    rcases ZFSet.mem_pair.mp hx with rfl|rfl
    · exact hu
    · exact hv
  have hu' : u ∈ ({u,v} : V) := ZFSet.mem_pair.mpr (Or.inl rfl)
  have hv' : v ∈ ({u,v} : V) := ZFSet.mem_pair.mpr (Or.inr rfl)
  obtain ⟨x,hx,hmin⟩ := ho.least _ (h.pairing _ (h.transitive hw hu) _
    (h.transitive hw hv)) sub ⟨u,hu'⟩
  rcases ZFSet.mem_pair.mp hx with rfl|rfl
  · exact Or.inl (hmin _ hv')
  · exact Or.inr (hmin _ hu')

/-- The tested subset need not belong to any particular universe. -/
theorem external_least (ho : IndexOrder M W L) (h : TransitiveZF M)
    (hw : W ∈ M) (hl : L ∈ M) (hb : B ⊆ W) (hn : ∃ u, u ∈ B) :
    ∃ u ∈ B, ∀ v ∈ B, ZFSet.pair u v ∈ L := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨C,_,cert,y,hy,he⟩ := ho.ranked h hw hl (hb ha)
  by_contra hbad
  have impossible (t : V) (ht : t ∈ M) : ∀ x ∈ B, ZFSet.pair x t ∈ C → False := by
    induction t using ZFSet.inductionOn with
    | h t ih =>
      intro x hx hxt
      have fail : ¬∀ u ∈ B, ZFSet.pair x u ∈ L := fun e => hbad ⟨x,hx,e⟩
      push Not at fail
      obtain ⟨u,hu,hxu⟩ := fail
      have hux := (ho.comparable h hw (hb hx) (hb hu)).resolve_left hxu
      have ne : u ≠ x := by
        intro eq
        subst u
        exact hxu hux
      obtain ⟨v,hv,he'⟩ := cert x (hb hx) t ht hxt u (hb hu) ⟨hux,ne⟩
      exact ih v hv (h.transitive ht hv) u hu he'
  exact impossible y hy a ha he

theorem upward (ho : IndexOrder M W L) (h : TransitiveZF M)
    (hw : W ∈ M) (hl : L ∈ M) : IndexOrder N W L :=
  ⟨ho.antisymm,ho.trans,fun _ _ => ho.external_least h hw hl⟩

end IndexOrder
end Idempotent_Ultrafilters.Universe
