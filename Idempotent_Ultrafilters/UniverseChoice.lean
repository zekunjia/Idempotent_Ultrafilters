module

public import Idempotent_Ultrafilters.UniverseSequence

/-! # Internal choice and dependent choice

Choice gives a set of ordered pairs in the model, not an external
selection function. Likewise a path must have its entire graph in the
model. No choice assumption is needed to follow an existing selector.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {A R g a : V}

def Serial (A R : V) :=
  ∀ x ∈ A, ∃ y ∈ A, ZFSet.pair x y ∈ R

def Selects (A R g : V) :=
  Functional g ∧ ∀ x ∈ A, ∃ y ∈ A, ZFSet.pair x y ∈ g ∧ ZFSet.pair x y ∈ R

def InternalChoice (M : Set V) :=
  ∀ B ∈ M, (∀ b ∈ B, ∃ y, y ∈ b) →
    ∃ g ∈ M, Functional g ∧ ∀ b ∈ B, ∃ y ∈ b, ZFSet.pair b y ∈ g

def RelationChoice (M : Set V) :=
  ∀ A ∈ M, ∀ R ∈ M, Serial A R → ∃ g ∈ M, Selects A R g

def HasPath (M : Set V) (A R a : V) :=
  ∃ s : ℕ → V, omegaGraph s ∈ M ∧ s 0 = a ∧
    (∀ i, s i ∈ A) ∧ ∀ i, ZFSet.pair (s i) (s (i+1)) ∈ R

/-- The pointed form of dependent choice: the initial element is prescribed. -/
def DependentChoice (M : Set V) :=
  ∀ A ∈ M, ∀ R ∈ M, Serial A R → ∀ a ∈ A, HasPath M A R a

theorem Selects.path (hs : Selects A R g) (h : TransitiveZF M)
    (hA : A ∈ M) (hg : g ∈ M) (ha : a ∈ A) : HasPath M A R a := by
  let s : ℕ → V := Nat.rec a (fun _ x => applyGraph g x)
  have hstep (i : ℕ) : s (i+1) = applyGraph g (s i) := rfl
  have he : Endomap M (applyGraph g) :=
    fun hx => (Term.param hg).app hx h (fun _ _ => hs.1)
  have next (i) (hi : s i ∈ A) :
      s (i+1) ∈ A ∧ ZFSet.pair (s i) (s (i+1)) ∈ R := by
    obtain ⟨y,hy,hy',hr⟩ := hs.2 _ hi
    rw [hstep,hs.1.apply_eq hy']
    exact ⟨hy,hr⟩
  have mem (i) : s i ∈ A := by
    induction i with
    | zero => exact ha
    | succ i ih => exact (next i ih).1
  exact ⟨s,orbit_mem h he (h.transitive hA ha) rfl hstep,rfl,mem,
    fun i => (next i (mem i)).2⟩

theorem RelationChoice.dependentChoice (hc : RelationChoice M) (h : TransitiveZF M) :
    DependentChoice M := by
  intro A hA R hr ht a ha
  obtain ⟨g,hg,hs⟩ := hc A hA R hr ht
  exact hs.path h hA hg ha

def successors (A R x : V) : V :=
  ZFSet.sep (fun y => ZFSet.pair x y ∈ R) A

@[simp] theorem mem_successors {x y : V} :
    y ∈ successors A R x ↔ y ∈ A ∧ ZFSet.pair x y ∈ R := ZFSet.mem_sep

theorem successors_mem (h : TransitiveZF M) (hA : A ∈ M)
    (hr : R ∈ M) {x : V} (hx : x ∈ M) : successors A R x ∈ M := by
  have hp := (Term.param hr).relation (Term.param hx) (first M 0) h
  obtain ⟨t,ht,he⟩ := hp.separate h hA
  have e : t = successors A R x :=
    ZFSet.ext fun z => (he z).trans mem_successors.symm
  rwa [← e]

theorem successors_definable (h : TransitiveZF M) (hA : A ∈ M) (hr : R ∈ M) :
    Endomap M (successors A R) := by
  intro k x hx
  apply Term.of_graph (fun v hv => successors_mem h hA hr (hx.closed v hv))
  have y := first M (k+1)
  have he := (y.mem (first M k).weaken).iff
    ((y.mem (Term.param hA)).and ((Term.param hr).relation hx.weaken.weaken y h))
  apply he.all.congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero,← mem_successors]
  have hs := successors_mem h hA hr (hx.closed (drop v) (fun i => hv i.succ))
  exact ⟨fun heq => h.extensionality (hv 0) hs heq, fun e _ _ => by rw [e]; rfl⟩

/-- A functional graph on the given domain, obtained by replacement. -/
theorem Endomap.graph {F : V → V} (hF : Endomap M F) (h : TransitiveZF M) (hA : A ∈ M) :
    ∃ g ∈ M, Functional g ∧ ∀ x ∈ A, ZFSet.pair x (F x) ∈ g := by
  obtain ⟨g,hg,he⟩ := (hF (first M 0)).graph_mem h hA
  have pair (x y : V) : ZFSet.pair x y ∈ g ↔ x ∈ A ∧ F x = y := by
    rw [he]
    simp only [ZFSet.pair_inj]
    constructor
    · rintro ⟨z,hz,rfl,e⟩
      exact ⟨hz,e⟩
    · exact fun hh => ⟨x,hh.1,rfl,hh.2⟩
  exact ⟨g,hg,fun x y z hxy hxz =>
    ((pair x y).mp hxy).2.symm.trans ((pair x z).mp hxz).2,
    fun x hx => (pair x _).mpr ⟨hx,rfl⟩⟩

/-- Apply choice to the family of nonempty fibers and use replacement to
collect the selected edges. No enumeration of the domain is needed. -/
theorem InternalChoice.relationChoice (hc : InternalChoice M) (h : TransitiveZF M) :
    RelationChoice M := by
  intro A hA R hr ht
  have hsucc : Endomap M (successors A R) := successors_definable h hA hr
  obtain ⟨B,hB,hb⟩ := (hsucc (first M 0)).image h hA
  have hne : ∀ b ∈ B, ∃ y, y ∈ b := by
    intro b hm
    obtain ⟨x,hx,rfl⟩ := (hb b).mp hm
    obtain ⟨y,hy,he⟩ := ht x hx
    exact ⟨y,mem_successors.mpr ⟨hy,he⟩⟩
  obtain ⟨f,hf,hfun,hc'⟩ := hc B hB hne
  have happ : Endomap M (fun x => applyGraph f (successors A R x)) :=
    fun hx => (Term.param hf).app (hsucc hx) h (fun _ _ => hfun)
  obtain ⟨g,hg,hg',he⟩ := happ.graph h hA
  refine ⟨g,hg,hg',?_⟩
  intro x hx
  have hmem : successors A R x ∈ B := (hb _).mpr ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hy'⟩ := hc' _ hmem
  obtain ⟨hya,hyr⟩ := mem_successors.mp hy
  exact ⟨y,hya,(hfun.apply_eq hy') ▸ he x hx,hyr⟩

theorem InternalChoice.dependentChoice (hc : InternalChoice M) (h : TransitiveZF M) :
    DependentChoice M :=
  (hc.relationChoice h).dependentChoice h

end Idempotent_Ultrafilters.Universe
