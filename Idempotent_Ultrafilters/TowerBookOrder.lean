module

public import Idempotent_Ultrafilters.TowerRecursion
public import Idempotent_Ultrafilters.CollapseModels
public import Idempotent_Ultrafilters.OrderContinuum
public import Idempotent_Ultrafilters.CutSmall

/-!
# Enumerating a short well-order along the first uncountable ordinal

Recursively take the least element not yet used, returning the empty set
if none remains. An omitted element would bound all entries in its small
initial segment. Reversing the injective part of the graph would then
enumerate the first uncountable ordinal from a small set.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName

variable {M : Set V} {A L K : V}

namespace Book

private def Fresh (i T y : V) := ∀ j ∈ i, ZFSet.pair j y ∉ T

private def Next (A L i T y : V) :=
  (y ∈ A ∧ Fresh i T y ∧ ∀ x ∈ A, Fresh i T x → ZFSet.pair y x ∈ L) ∨
  (y = ∅ ∧ ∀ x ∈ A, ¬ Fresh i T x)

private theorem fresh_def (h : TransitiveZF M) {k : ℕ} {i t y : Env k → V}
    (hi : Term M i) (ht : Term M t) (hy : Term M y) :
    Definable M fun v => Fresh (i v) (t v) (y v) := by
  unfold Fresh
  apply ball h hi
  exact (ht.weaken.relation (first M k) hy.weaken h).neg

private theorem next_def (h : TransitiveZF M) (ma : A ∈ M) (ml : L ∈ M) :
    Definable M fun v : Env 3 => Next A L (v 0) (v 1) (v 2) := by
  have i := first M 2
  have t := (first M 1).weaken
  have y := (first M 0).weaken.weaken
  have x := first M 3
  have f := fresh_def h i.weaken t.weaken x
  apply Definable.or
  · apply (y.mem (Term.param ma)).and
    apply (fresh_def h i t y).and
    apply ball h (Term.param ma)
    exact f.imp ((Term.param ml).relation y.weaken x h)
  · apply (y.eq (Term.param h.empty)).and
    apply ball h (Term.param ma)
    exact f.neg

private theorem total (h : TransitiveZF M) (ma : A ∈ M) (well : IndexOrder M A L)
    (i : V) (mi : i ∈ M) (T : V) (mt : T ∈ M) :
    ∃! y, y ∈ M ∧ Next A L i T y := by
  obtain ⟨B,mb,eb⟩ := (fresh_def h (Term.param mi) (Term.param mt) (first M 0)).separate h ma
  by_cases ex : ∃ y, y ∈ B
  · obtain ⟨y,hy,le⟩ := well.least B mb (fun _ a => ((eb _).mp a).1) ex
    obtain ⟨ay,fy⟩ := (eb _).mp hy
    refine ⟨y,⟨h.transitive ma ay,Or.inl ⟨ay,fy,fun x ax fx =>
      le x ((eb x).mpr ⟨ax,fx⟩)⟩⟩,?_⟩
    rintro z ⟨_,⟨az,fz,zle⟩|⟨_,no⟩⟩
    · exact well.antisymm z az y ay (zle y ay fy) (le z ((eb z).mpr ⟨az,fz⟩))
    · exact (no y ay fy).elim
  · have no : ∀ x ∈ A, ¬ Fresh i T x := fun x ax fx => ex ⟨x,(eb x).mpr ⟨ax,fx⟩⟩
    refine ⟨∅,⟨h.empty,Or.inr ⟨rfl,no⟩⟩,?_⟩
    rintro z ⟨_,⟨az,fz,_⟩|⟨e,_⟩⟩
    · exact (no z az fz).elim
    · exact e

private theorem exhausted (h : TransitiveZF M) (k : FirstUncountable M K)
    (short : ShortOrder M A L) {f : V → V} (mf : graph K f ∈ M)
    (step : ∀ i ∈ K, Next A L i (graph i f) (f i)) :
    ∀ y ∈ A, ∃ i ∈ K, f i = y := by
  intro y ay
  by_contra miss
  have valid (i : V) (hi : i ∈ K) :
      f i ∈ A ∧ Fresh i (graph i f) (f i) ∧ ZFSet.pair (f i) y ∈ L := by
    have fy : Fresh i (graph i f) y := fun j hj p =>
      miss ⟨j,k.2.1.subset_of_mem hi hj,(pair_mem_graph.mp p).2⟩
    obtain ⟨a,b,e⟩ := (step i hi).resolve_right fun no => no.2 y ay fy
    exact ⟨a,b,e _ ay fy⟩
  have inj (i : V) (hi : i ∈ K) (j : V) (hj : j ∈ K) (e : f i = f j) : i = j := by
    rcases (k.2.1.mem hi).mem_trichotomous (k.2.1.mem hj) with l|eq|l
    · exact ((valid j hj).2.1 i l (pair_mem_graph.mpr ⟨l,e⟩)).elim
    · exact eq
    · exact ((valid i hi).2.1 j l (pair_mem_graph.mpr ⟨l,e.symm⟩)).elim
  let C := ZFSet.sep (fun x => ZFSet.pair x y ∈ L) A
  obtain ⟨g,mg,fn,hit⟩ := short.2 y ay
  have sc : SmallSet M C := ⟨g,mg,fn,fun x hx =>
    hit x (ZFSet.mem_sep.mp hx).1 (ZFSet.mem_sep.mp hx).2⟩
  have i := first M 0
  have t := (Term.param mf).app i h (fun _ _ => graph.fn _ _)
  obtain ⟨R,mr,er⟩ := (t.pair i h).image h k.1
  have pair (x j : V) : ZFSet.pair x j ∈ R ↔ j ∈ K ∧ f j = x := by
    rw [er]
    constructor
    · rintro ⟨u,hu,e⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨hu,(graph.apply f hu).symm⟩
    · rintro ⟨hj,rfl⟩
      exact ⟨j,hj,congrArg (fun w => ZFSet.pair w j) (graph.apply f hj)⟩
  apply k.2.2.1
  apply sc.of_cover h mr
  · intro x a b ha hb
    obtain ⟨ka,ea⟩ := (pair _ _).mp ha
    obtain ⟨kb,eb⟩ := (pair _ _).mp hb
    exact inj _ ka _ kb (ea.trans eb.symm)
  · intro j hj
    obtain ⟨aj,_,ej⟩ := valid j hj
    exact ⟨_,ZFSet.mem_sep.mpr ⟨aj,ej⟩,(pair _ _).mpr ⟨hj,rfl⟩⟩

theorem enumerate (h : TransitiveZF M) (k : FirstUncountable M K) (ma : A ∈ M)
    (ml : L ∈ M) (short : ShortOrder M A L) :
    ∃ f : V → V, graph K f ∈ M ∧ ∀ y ∈ A, ∃ i ∈ K, f i = y := by
  obtain ⟨f,mf,t⟩ := recursion h k.1 k.2.1 (next_def h ma ml) (total h ma short.1)
  exact ⟨f,mf,exhausted h k short mf t⟩

end Book

end Idempotent_Ultrafilters.Universe.Tower
