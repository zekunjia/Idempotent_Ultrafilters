module

public import Idempotent_Ultrafilters.UniverseFusion
public import Idempotent_Ultrafilters.UniverseZorn

/-!
# Real tags from an internally well-ordered cover

For each input and each fixed real tag, minimize over indices of codes
of admissible successors. Only subsets of the index set obtained by
separation inside the model need have a least element. The resulting
partial function is itself a set in the model. There is no choice of
a distinguished tag for each input.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

/-- A serial relation has a single-valued refinement with a real tag
added to the input. At least one tag works at each input. -/
def Tagged (M : Set V) :=
  ∀ A ∈ M, ∀ R ∈ M, Serial A R → ∃ g ∈ M, Functional g ∧
    ∀ x ∈ A, ∃ X ∈ reals M, ∃ y ∈ A,
      ZFSet.pair x y ∈ R ∧ ZFSet.pair (ZFSet.pair x (real X)) y ∈ g

/-- The ordering is coded by its non-strict graph. Well-ordering
is tested only on internal subsets. -/
structure IndexOrder (M : Set V) (W L : V) : Prop where
  antisymm : ∀ u ∈ W, ∀ v ∈ W, ZFSet.pair u v ∈ L → ZFSet.pair v u ∈ L → u = v
  trans : ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W,
    ZFSet.pair u v ∈ L → ZFSet.pair v w ∈ L → ZFSet.pair u w ∈ L
  least : ∀ B ∈ M, B ⊆ W → (∃ u, u ∈ B) → ∃ u ∈ B, ∀ v ∈ B, ZFSet.pair u v ∈ L

/-- Every internal set is covered by an internal partial map on the
product of an internally well-ordered set with the model's reals.
Values outside the desired range are immaterial. -/
def Cover (M : Set V) :=
  ∀ A ∈ M, ∃ W ∈ M, ∃ L ∈ M, IndexOrder M W L ∧
    ∃ F ∈ M, Functional F ∧ ∀ y ∈ A, ∃ w ∈ W, ∃ X ∈ reals M,
      ZFSet.pair (ZFSet.pair w (real X)) y ∈ F

namespace Cover

variable {M : Set V} {A R W L F : V} {k : ℕ} {x t w y : Env k → V}

def Admits (A R F x t w : V) :=
  ∃ y ∈ A, ZFSet.pair x y ∈ R ∧ ZFSet.pair (ZFSet.pair w t) y ∈ F

def Selected (A R W L F x t y : V) :=
  ZFSet.pair x y ∈ R ∧ ∃ w ∈ W, ZFSet.pair (ZFSet.pair w t) y ∈ F ∧
    ∀ u ∈ W, Admits A R F x t u → ZFSet.pair w u ∈ L

theorem admits_def (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M) (hf : F ∈ M)
    (hx : Term M x) (ht : Term M t) (hw : Term M w) :
    Definable M (fun v => Admits A R F (x v) (t v) (w v)) := by
  unfold Admits
  apply Tower.bex h (Term.param ha)
  let a := first M k
  exact ((Term.param hr).relation hx.weaken a h).and
    ((Term.param hf).relation ((hw.pair ht h).weaken) a h)

theorem selected_def (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M)
    (hw : W ∈ M) (hl : L ∈ M) (hf : F ∈ M)
    (hx : Term M x) (ht : Term M t) (hy : Term M y) :
    Definable M (fun v => Selected A R W L F (x v) (t v) (y v)) := by
  unfold Selected
  apply ((Term.param hr).relation hx hy h).and
  apply Tower.bex h (Term.param hw)
  let a := first M k
  apply ((Term.param hf).relation (a.pair ht.weaken h) hy.weaken h).and
  apply Tower.ball h (Term.param hw)
  let b := first M (k+1)
  exact (admits_def h ha hr hf hx.weaken.weaken ht.weaken.weaken b).imp
    ((Term.param hl).relation a.weaken b h)

variable {a b c d : V}

theorem unique (ho : IndexOrder M W L) (hF : Functional F) (hb : b ∈ A) (hc : c ∈ A)
    (h₁ : Selected A R W L F a d b) (h₂ : Selected A R W L F a d c) : b = c := by
  obtain ⟨hr,u,hu,he,hle⟩ := h₁
  obtain ⟨hr',v,hv,he',hle'⟩ := h₂
  have eq := ho.antisymm u hu v hv (hle v hv ⟨c,hc,hr',he'⟩) (hle' u hu ⟨b,hb,hr,he⟩)
  subst v
  exact hF he he'

theorem select (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M)
    (hw : W ∈ M) (ho : IndexOrder M W L) (hf : F ∈ M) (hx : a ∈ M) (ht : d ∈ M)
    (hne : ∃ u ∈ W, Admits A R F a d u) :
    ∃ y ∈ A, Selected A R W L F a d y := by
  obtain ⟨B,hb,he⟩ := (admits_def h ha hr hf (Term.param hx) (Term.param ht)
    (first M 0)).separate h hw
  obtain ⟨u,hu,hs⟩ := hne
  obtain ⟨w,hw',hle⟩ := ho.least B hb (fun _ hz => ((he _).mp hz).1)
    ⟨u,(he u).mpr ⟨hu,hs⟩⟩
  obtain ⟨hw'',y,hy,hxy,hwy⟩ := (he _).mp hw'
  exact ⟨y,hy,hxy,w,hw'',hwy,fun v hv hv' => hle v ((he v).mpr ⟨hv,hv'⟩)⟩

def Edge (M : Set V) (A R W L F z : V) :=
  ∃ x ∈ A, ∃ t ∈ family (reals M), ∃ y ∈ A,
    z = ZFSet.pair (ZFSet.pair x t) y ∧ Selected A R W L F x t y

theorem graph (h : TransitiveZF M) (ha : A ∈ M) (hr : R ∈ M)
    (hw : W ∈ M) (hl : L ∈ M) (hf : F ∈ M) :
    ∃ g ∈ M, ∀ z, z ∈ g ↔ Edge M A R W L F z := by
  obtain ⟨T,ht,ht'⟩ := Fusion.bound h ha (reals_mem h)
  obtain ⟨B,hb,hb'⟩ := Fusion.bound h ht ha
  have hd : Definable M (fun v : Env 1 => Edge M A R W L F (v 0)) := by
    unfold Edge
    apply Tower.bex h (Term.param ha)
    apply Tower.bex h (Term.param (reals_mem h))
    apply Tower.bex h (Term.param ha)
    let x := (first M 1).weaken.weaken
    let t := (first M 2).weaken
    let y := first M 3
    let z := (first M 0).weaken.weaken.weaken
    exact (z.eq ((x.pair t h).pair y h)).and (selected_def h ha hr hw hl hf x t y)
  obtain ⟨g,hg,he⟩ := hd.separate h hb
  refine ⟨g,hg,fun z => (he z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,hx,t,htm,y,hy,rfl,_⟩
  exact hb' _ (ht' _ hx _ htm) _ hy

theorem tagged (hc : Cover M) (h : TransitiveZF M) : Tagged M := by
  intro A ha R hr hs
  obtain ⟨W,hw,L,hl,ho,F,hf,hF,hcover⟩ := hc A ha
  obtain ⟨g,hg,he⟩ := graph h ha hr hw hl hf
  refine ⟨g,hg,?_,?_⟩
  · intro a b c hb hc'
    obtain ⟨x,_,t,_,y,hy,e,h₁⟩ := (he _).mp hb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨x',_,t',_,z,hz,e',h₂⟩ := (he _).mp hc'
    rw [ZFSet.pair_inj,ZFSet.pair_inj] at e'
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e'
    exact unique ho hF hy hz h₁ h₂
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hs x hx
    obtain ⟨w,hw',X,hX,hwy⟩ := hcover y hy
    obtain ⟨z,hz,hsel⟩ := select h ha hr hw ho hf (h.transitive ha hx) (mem_reals.mp hX)
      ⟨w,hw',y,hy,hxy,hwy⟩
    exact ⟨X,hX,z,hz,hsel.1,(he _).mpr ⟨x,hx,_,mem_family.mpr hX,z,hz,rfl,hsel⟩⟩

end Cover

end Idempotent_Ultrafilters.Universe
