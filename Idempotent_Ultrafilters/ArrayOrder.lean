module

public import Idempotent_Ultrafilters.RawGather
public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.UniverseLeast
public import Idempotent_Ultrafilters.UniverseRealChoice
public import Idempotent_Ultrafilters.UniverseWellOrder

/-!
# A well-order from a family of binary arrays

An internal well-order on a covering domain induces an internal well-order
on the target by taking the first representative in each fiber. For arrays
the map records the indices of the rows belonging to a fixed family p.
Neither an external choice of representatives nor a choice principle in
the model is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V}

/-- Pull back the order of the representatives. Extra possible values of
the map outside the target set are harmless. -/
theorem IndexOrder.orders_image {W L A : V} {f : V → V} (well : IndexOrder M W L)
    (h : TransitiveZF M) (mw : W ∈ M) (ml : L ∈ M) (ma : A ∈ M)
    (hf : Endomap M f) (onto : ∀ a ∈ A, ∃ w ∈ W, f w = a) :
    ∃ R ∈ M, IndexOrder M A R := by
  obtain ⟨g,mg,funG,pick⟩ := well.picks h mw ml
  let fiber (a : V) := ZFSet.sep (fun w => f w = a) W
  have mf : Endomap M fiber := by
    intro k a ha
    exact WellOrdering.restrictTerm h mw (fun v w => f w = a v)
      ((hf (first M k)).eq ha.weaken)
  let rep (a : V) := applyGraph g (fiber a)
  have mr : Endomap M rep := fun ha =>
    (Term.param mg).app (mf ha) h (fun _ _ => funG)
  have spec (a : V) (ha : a ∈ A) : rep a ∈ W ∧ f (rep a) = a := by
    obtain ⟨w,hw,e⟩ := onto a ha
    exact ZFSet.mem_sep.mp (pick _ (mf.closed (h.transitive ma ha))
      (fun _ hz => (ZFSet.mem_sep.mp hz).1) ⟨w,ZFSet.mem_sep.mpr ⟨hw,e⟩⟩)
  obtain ⟨R,mR,er⟩ := relation_set h ma ma
    (R := fun a b => ZFSet.pair (rep a) (rep b) ∈ L)
    ((Term.param ml).relation (mr (first M 1)) (mr (first M 0).weaken) h)
  have edge (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ A) :
      ZFSet.pair a b ∈ R ↔ ZFSet.pair (rep a) (rep b) ∈ L := by
    rw [er]
    constructor
    · rintro ⟨x,_,y,_,he,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact he
    · exact fun he => ⟨a,ha,b,hb,he,rfl⟩
  refine ⟨R,mR,⟨?_,?_,?_⟩⟩
  · intro a ha b hb ab ba
    have e := well.antisymm _ (spec a ha).1 _ (spec b hb).1
      ((edge _ ha _ hb).mp ab) ((edge _ hb _ ha).mp ba)
    exact (spec a ha).2.symm.trans ((congrArg f e).trans (spec b hb).2)
  · intro a ha b hb c hc ab bc
    exact (edge _ ha _ hc).mpr (well.trans _ (spec a ha).1 _ (spec b hb).1 _ (spec c hc).1
      ((edge _ ha _ hb).mp ab) ((edge _ hb _ hc).mp bc))
  · rintro C mc sub ⟨a,ha⟩
    obtain ⟨I,mi,ei⟩ := (mr (first M 0)).image h mc
    have inc : I ⊆ W := by
      intro w hw
      obtain ⟨b,hb,rfl⟩ := (ei w).mp hw
      exact (spec b (sub hb)).1
    obtain ⟨w,hw,minimal⟩ := well.least I mi inc ⟨rep a,(ei _).mpr ⟨a,ha,rfl⟩⟩
    obtain ⟨b,hb,rfl⟩ := (ei w).mp hw
    exact ⟨b,hb,fun c hc => (edge _ (sub hb) _ (sub hc)).mpr
      (minimal _ ((ei _).mpr ⟨c,hc,rfl⟩))⟩

/-- A well-ordered family of arrays realizes every real by testing rows
against p. The hypothesis on p is only that it is internally coded. -/
theorem array_orders_reals (h : TransitiveZF M) {B p : Mixed.Family}
    (b : family B ∈ M) (inB : B ⊆ reals M) (mp : family p ∈ M)
    {L : V} (ml : L ∈ M) (well : IndexOrder M (family B) L)
    (onto : ∀ r ∈ reals M, ∃ y ∈ B, ∀ i : ℕ,
      i ∈ r ↔ {k : ℕ | Bases.cell i k ∈ y} ∈ p) : OrdersReals M := by
  let read (x : V) := real {i : ℕ | x ∈ family (reals M) ∧
    {k : ℕ | nat (Bases.cell i k) ∈ x} ∈ p}
  have hd : Endomap M read := by
    intro l x hx
    apply realAbstraction h (fun v i => x v ∈ family (reals M) ∧
      {k : ℕ | nat (Bases.cell i k) ∈ x v} ∈ p)
    apply (hx.weaken.mem (Term.param (reals_mem h))).and
    have i := (first M l).num h
    have row := realAbstraction h (fun v k => nat (Bases.cell (num (v 0)) k) ∈ x (drop v))
      ((numbered h i.lift ((first M (l+1)).num h)).mem hx.weaken.weaken)
    exact (row.mem (Term.param mp)).congr fun _ _ => mem_family
  apply well.orders_image h b ml (reals_mem h) hd
  intro a ha
  obtain ⟨r,hr,rfl⟩ := mem_family_iff.mp ha
  obtain ⟨y,hy,ey⟩ := onto r hr
  refine ⟨real y,mem_family.mpr hy,congrArg real (Set.ext fun i => ?_)⟩
  simp only [Set.mem_ofPred_eq,mem_family,mem_real,inB hy,true_and]
  exact (ey i).symm

end Idempotent_Ultrafilters.Universe
