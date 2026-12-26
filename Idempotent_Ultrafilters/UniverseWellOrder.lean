module

public import Idempotent_Ultrafilters.UniverseChoicePicks
public import Idempotent_Ultrafilters.UniverseCover
public import Idempotent_Ultrafilters.UniverseTransitive

/-!
# Internal well-ordering from choice

Start with the empty subset of W. Enlarge a stage by a point chosen
from its complement in W, and close under internal nonempty chain
unions. In the least such tower, points are ordered by their first
appearance. For an internal nonempty subset B, the union of the stages
disjoint from B has a successor adding exactly one member of B.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {W : V}

namespace WellOrdering

variable {k : ℕ} {g A T : V}

/-- An internal subset term built by separation on a fixed domain. -/
theorem restrictTerm (h : TransitiveZF M) (hw : W ∈ M) (P : Env k → V → Prop)
    (hp : Definable M (fun v : Env (k+1) => P (drop v) (v 0))) :
    Term M (fun v => ZFSet.sep (P v) W) := by
  have hm (v : Env k) (hv : ∀ i, v i ∈ M) : ZFSet.sep (P v) W ∈ M := by
    obtain ⟨y,hy,he⟩ := hp.slice h hw hv
    have eq : ZFSet.sep (P v) W = y := by
      ext z
      simp only [ZFSet.mem_sep,he,drop_cons,Fin.cons_zero]
    rwa [eq]
  apply Term.of_graph hm
  let z := first M (k+1)
  have d := (z.mem (first M k).weaken).iff ((z.mem (Term.param hw)).and
    (hp.reindex (liftIndex (Fin.succ : Fin k → Fin (k+1)))))
  apply d.all.congr
  intro v hv
  simp only [cons_comp,drop_cons,Fin.cons_zero]
  exact ⟨fun he => h.extensionality (hv 0) (hm (drop v) (fun i => hv i.succ))
    (fun a ha => (he a ha).trans ZFSet.mem_sep.symm),
    fun he a _ => by rw [he]; exact ZFSet.mem_sep⟩

def rest (W x : V) := ZFSet.sep (fun z => z ∉ x) W

noncomputable def grow (W g x : V) :=
  ZFSet.sep (fun z => z ∈ x ∨ z = applyGraph g (rest W x)) W

theorem restMap (h : TransitiveZF M) (hw : W ∈ M) : Endomap M (rest W) := by
  intro k x hx
  exact restrictTerm h hw (fun v z => z ∉ x v) ((first M k).mem hx.weaken).neg

theorem growMap (h : TransitiveZF M) (hw : W ∈ M) (hg : g ∈ M) (hu : Functional g) :
    Tower.Map M (grow W g) := by
  intro k x hx
  let r := (Term.param hg).app (restMap h hw hx) h (fun _ _ => hu)
  let z := first M k
  exact restrictTerm h hw (fun v a => a ∈ x v ∨ a = applyGraph g (rest W (x v)))
    ((z.mem hx.weaken).or (z.eq r.weaken))

theorem closed (h : TransitiveZF M) (hw : W ∈ M) (hg : g ∈ M) (hu : Functional g)
    (hp : ∀ b, b ∈ A ↔ b ∈ M ∧ b ⊆ W) : Tower.Closed M ∅ (grow W g) A := by
  have hf : Endomap M (grow W g) := growMap h hw hg hu
  refine ⟨(hp _).mpr ⟨h.empty,fun z hz => (ZFSet.notMem_empty z hz).elim⟩,?_,?_⟩
  · intro x hx
    exact (hp _).mpr ⟨hf.closed ((hp _).mp hx).1,fun _ hz => (ZFSet.mem_sep.mp hz).1⟩
  · intro C hc hs _ _
    exact (hp _).mpr ⟨h.unions _ hc,Tower.union_sub fun x hx => ((hp x).mp (hs hx)).2⟩

def Earlier (T a b : V) := ∀ x ∈ T, b ∈ x → a ∈ x

theorem relation (h : TransitiveZF M) (hw : W ∈ M) (ht : T ∈ M) :
    ∃ L ∈ M, ∀ a ∈ W, ∀ b ∈ W, ZFSet.pair a b ∈ L ↔ Earlier T a b := by
  obtain ⟨D,hd,hcross⟩ := cross_mem h hw hw
  have hp : Definable M (fun v : Env 1 => ∃ a ∈ W, ∃ b ∈ W,
      ZFSet.pair a b = v 0 ∧ Earlier T a b) := by
    apply Tower.bex h (Term.param hw)
    apply Tower.bex h (Term.param hw)
    let a := (first M 1).weaken
    let b := first M 2
    apply ((a.pair b h).eq (first M 0).weaken.weaken).and
    unfold Earlier
    apply Tower.ball h (Term.param ht)
    let c := first M 3
    exact (b.weaken.mem c).imp (a.weaken.mem c)
  obtain ⟨L,hl,he⟩ := hp.separate h hd
  refine ⟨L,hl,fun a ha b hb => ?_⟩
  rw [he]
  constructor
  · rintro ⟨_,x,_,y,_,e,hr⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact hr
  · exact fun hr => ⟨(hcross _).mpr ⟨a,ha,b,hb,rfl⟩,a,ha,b,hb,rfl,hr⟩

/-- For an internal nonempty subset, there is a first member, and
no other member appears as early. -/
theorem entry (h : TransitiveZF M) (hw : W ∈ M)
    (pick : ∀ C ∈ M, C ⊆ W → (∃ y, y ∈ C) → applyGraph g C ∈ C)
    (t : Tower.Least M ∅ A T (grow W g)) (hf : Tower.Map M (grow W g))
    (inc : ∀ x ∈ T, x ⊆ grow W g x)
    {B : V} (hb : B ∈ M) (hbw : B ⊆ W) (hn : ∃ y, y ∈ B) :
    ∃ a ∈ B, ∀ b ∈ B, Earlier T a b ∧ (Earlier T b a → b = a) := by
  have hd : Definable M (fun v : Env 1 => ∀ z ∈ B, z ∉ v 0) := by
    apply Tower.ball h (Term.param hb)
    exact ((first M 1).mem (first M 0).weaken).neg
  obtain ⟨C,hc,he⟩ := hd.separate h t.internal
  have hs : C ⊆ T := fun _ hx => ((he _).mp hx).1
  have h0 : (∅ : V) ∈ C := (he _).mpr ⟨t.closed.1,fun z _ => ZFSet.notMem_empty z⟩
  have hchain : Tower.Chain C := fun x hx y hy => t.total h inc hf x (hs hx) y (hs hy)
  let x := ZFSet.sUnion C
  have hx : x ∈ T := t.closed.2.2 C hc hs ⟨_,h0⟩ hchain
  have disjoint (b : V) (hb' : b ∈ B) : b ∉ x := by
    intro hbx
    obtain ⟨c,hc',he'⟩ := ZFSet.mem_sUnion.mp hbx
    exact ((he _).mp hc').2 b hb' he'
  let a := applyGraph g (rest W x)
  obtain ⟨b,hb'⟩ := hn
  have ha : a ∈ rest W x :=
    pick _ (Endomap.closed (restMap h hw) (h.unions _ hc))
      (fun _ hz => (ZFSet.mem_sep.mp hz).1)
      ⟨b,ZFSet.mem_sep.mpr ⟨hbw hb',disjoint b hb'⟩⟩
  obtain ⟨haw,hax⟩ := ZFSet.mem_sep.mp ha
  have hnext := t.closed.2.1 _ hx
  have hadded : a ∈ grow W g x := ZFSet.mem_sep.mpr ⟨haw,Or.inr rfl⟩
  have only (u : V) (hu : u ∈ B) (hv : u ∈ grow W g x) : u = a :=
    ((ZFSet.mem_sep.mp hv).2).resolve_left (disjoint _ hu)
  have hab : a ∈ B := by
    by_contra hn
    have he' : grow W g x ∈ C := (he _).mpr
      ⟨hnext,fun u hu hv => hn ((only u hu hv) ▸ hu)⟩
    exact hax (Tower.sub_union he' hadded)
  refine ⟨a,hab,fun u hu => ⟨?_,fun hu' => only u hu (hu' _ hnext hadded)⟩⟩
  intro y hy huy
  have cut := t.cut h inc hx (t.extreme h inc hf _ hx) y hy
  exact (cut.resolve_left fun e => disjoint u hu (e huy)) hadded

end WellOrdering

/-- Zermelo well-ordering for sets in the model. No external choices
are used to construct the graph from the internal selector. -/
theorem InternalChoice.wellOrder (hc : InternalChoice M) (h : TransitiveZF M)
    (hw : W ∈ M) : ∃ L ∈ M, IndexOrder M W L := by
  obtain ⟨g,hg,hu,pick⟩ := hc.picks h W hw
  obtain ⟨A,hA,hp⟩ := h.power _ hw
  have hf : Tower.Map M (WellOrdering.grow W g) := WellOrdering.growMap h hw hg hu
  obtain ⟨T,t⟩ := Tower.least h h.empty hA hf (WellOrdering.closed h hw hg hu hp)
  have inc : ∀ x ∈ T, x ⊆ WellOrdering.grow W g x := by
    intro x hx z hz
    exact ZFSet.mem_sep.mpr ⟨((hp x).mp (t.subset hx)).2 hz,Or.inl hz⟩
  obtain ⟨L,hl,he⟩ := WellOrdering.relation h hw t.internal
  refine ⟨L,hl,⟨?_,?_,?_⟩⟩
  · intro u hu' v hv huv hvu
    have hs : ({u,v} : V) ⊆ W := by
      intro z hz
      rcases ZFSet.mem_pair.mp hz with rfl | rfl
      · exact hu'
      · exact hv
    have h₁ : u ∈ ({u,v} : V) := ZFSet.mem_pair.mpr (Or.inl rfl)
    have h₂ : v ∈ ({u,v} : V) := ZFSet.mem_pair.mpr (Or.inr rfl)
    have hm := h.pairing _ (h.transitive hw hu') _ (h.transitive hw hv)
    obtain ⟨a,ha,ha'⟩ := WellOrdering.entry h hw pick t hf inc hm hs ⟨u,h₁⟩
    rcases ZFSet.mem_pair.mp ha with rfl | rfl
    · exact ((ha' _ h₂).2 ((he _ hv _ hu').mp hvu)).symm
    · exact (ha' _ h₁).2 ((he _ hu' _ hv).mp huv)
  · intro u hu' v hv w hw' huv hvw
    apply (he _ hu' _ hw').mpr
    exact fun x hx hwx => (he _ hu' _ hv).mp huv x hx ((he _ hv _ hw').mp hvw x hx hwx)
  · intro B hb hs hn
    obtain ⟨a,ha,ha'⟩ := WellOrdering.entry h hw pick t hf inc hb hs hn
    exact ⟨a,ha,fun b hb' => (he _ (hs ha) _ (hs hb')).mpr (ha' b hb').1⟩

end Idempotent_Ultrafilters.Universe
