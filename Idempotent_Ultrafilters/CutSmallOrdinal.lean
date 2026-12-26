module

public import Idempotent_Ultrafilters.UniverseOrderAbsolute
public import Idempotent_Ultrafilters.LayerIndex

/-!
# An ordinal bound for an internally well-ordered set

A rank certificate assigns a value to an index and, for every earlier
index, a value in that value. Use the least cumulative layer containing
any certified value as a canonical label. Two different indices cannot
share this label: the earlier index would already have a value in a
strict predecessor layer. Collection bounds all these layers. Their
ordinal indices therefore give an internal partial surjection onto the
original set, without selecting a certificate for each index.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {W L x y Y : V}

namespace IndexOrder

def Reached (M : Set V) (W L x Y : V) :=
  ∃ C ∈ M, Certificate M W L C ∧ ∃ y ∈ Y, ZFSet.pair x y ∈ C

theorem reached_def (h : TransitiveZF M) (hw : W ∈ M) (hl : L ∈ M)
    {k : ℕ} {a b : Env k → V} (ha : Term M a) (hb : Term M b) :
    Definable M (fun v => Reached M W L (a v) (b v)) := by
  unfold Reached
  apply Hierarchy.exValue
  have c := first M k
  apply (certificate_def h hw hl c).and
  apply Tower.bex h hb.weaken
  exact c.weaken.relation ha.weaken.weaken (first M (k+1)) h

theorem first_reached (ho : IndexOrder M W L) (h : TransitiveZF M)
    (hw : W ∈ M) (hl : L ∈ M) (hx : x ∈ W) :
    ∃ Y ∈ M, Hierarchy.Least M (Reached M W L) x Y := by
  obtain ⟨C,hc,cert,z,hz,p⟩ := ho.ranked h hw hl hx
  obtain ⟨X,hX,he⟩ := Hierarchy.bounded h hz
  obtain ⟨Y,hY⟩ := Hierarchy.exists_least (P := Reached M W L) (x := x) (X := X)
    ⟨hX,C,hc,cert,z,he,p⟩
  exact ⟨Y,hY.1.1.mem h,hY⟩

theorem reached_injective (ho : IndexOrder M W L) (h : TransitiveZF M)
    (hw : W ∈ M) (hx : x ∈ W) (hy : y ∈ W)
    (ex : Hierarchy.Least M (Reached M W L) x Y)
    (ey : Hierarchy.Least M (Reached M W L) y Y) : x = y := by
  have bad (a b : V) (ha : a ∈ W) (hb : b ∈ W) (hab : Earlier L a b)
      (ea : Hierarchy.Least M (Reached M W L) a Y)
      (eb : Hierarchy.Least M (Reached M W L) b Y) : False := by
    obtain ⟨hl,C,hc,cert,z,hz,p⟩ := eb.1
    obtain ⟨u,hu,q⟩ := cert b hb z (h.transitive (hl.mem h) hz) p a ha hab
    obtain ⟨T,ht,htl,ut⟩ := hl.predecessor h (ZFSet.mem_sUnion.mpr ⟨z,hz,hu⟩)
    exact ea.2 T (htl.mem h) ht ⟨htl,C,hc,cert,u,ut,q⟩
  by_contra hn
  rcases ho.comparable h hw hx hy with he|he
  · exact bad _ _ hx hy ⟨he,hn⟩ ex ey
  · exact bad _ _ hy hx ⟨he,Ne.symm hn⟩ ey ex

theorem ordinal_cover (ho : IndexOrder M W L) (h : TransitiveZF M)
    (hw : W ∈ M) (hl : L ∈ M) :
    ∃ o ∈ M, o.IsOrdinal ∧ ∃ f ∈ M, Functional f ∧
      ∀ x ∈ W, ∃ i ∈ o, ZFSet.pair i x ∈ f := by
  have least := Hierarchy.least_def (P := Reached M W L)
    (reached_def h hw hl (Term.var M 1) (first M 1))
  obtain ⟨F,hf,pick⟩ := collect h (R := Hierarchy.Least M (Reached M W L)) least hw
    (fun _ hx => ho.first_reached h hw hl hx)
  obtain ⟨X,hX,fx⟩ := Hierarchy.bounded h hf
  obtain ⟨g,hg,eg⟩ := hX.index_graph h
  let R (i x : V) := ∃ Y ∈ X, ZFSet.pair Y i ∈ g ∧ Hierarchy.Least M (Reached M W L) x Y
  have test : Definable M (fun v : Env 2 => R (v 0) (v 1)) := by
    unfold R
    apply Tower.bex h (Term.param (hX.mem h))
    exact ((Term.param hg).relation (first M 2) (first M 1).weaken h).and
      (least.reindex (Fin.cons (0 : Fin 3) (fun _ : Fin 1 => 2)))
  have hi := Hierarchy.layerIndex_mem h (hX.mem h)
  obtain ⟨t,ht,et⟩ := relation_set h hi hw (R := R) test
  refine ⟨_,hi,hX.index_ordinal h,t,ht,?_,?_⟩
  · intro i a b ha hb
    obtain ⟨_,_,_,ha',⟨Y,_,pi,ea⟩,ep⟩ := (et _).mp ha
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp ep
    obtain ⟨_,_,_,hb',⟨Z,_,qi,eb⟩,eq⟩ := (et _).mp hb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    have yz := ea.1.1.index_injective eb.1.1 h
      (((eg Y _).mp pi).2.2.trans ((eg Z _).mp qi).2.2.symm)
    subst Z
    exact ho.reached_injective h hw ha' hb' ea eb
  · intro a ha
    obtain ⟨Y,hy,e⟩ := pick a ha
    have yx := hX.transitive h fx hy
    have bound := e.1.1.index_strict h yx
    have entry := (eg Y _).mpr ⟨yx,e.1.1,rfl⟩
    exact ⟨_,bound,(et _).mpr ⟨_,bound,a,ha,⟨Y,yx,entry,e⟩,rfl⟩⟩

end IndexOrder

end Idempotent_Ultrafilters.Universe
