module

public import Idempotent_Ultrafilters.UniverseLayers
public import Idempotent_Ultrafilters.UniverseZorn
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Definable transfinite recursion inside transitive models of ZF

A history records exactly the ordered pairs below a given ordinal. A
certificate for an entry contains the history below its key and checks
the recursion equation at every earlier key as well. By induction this
certificate cannot disagree with a prescribed solution. Replacement, not
closure under arbitrary external sequences, then gives the whole graph.

The reconstruction theorem only uses single-valuedness. The existence
theorem also assumes totality on internal inputs.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Hierarchy

variable {M : Set V} {K a i y z : V} {f : V → V} {P : V → V → V → Prop}

noncomputable def graph (a : V) (f : V → V) : V :=
  ZFSet.range fun i : {x : V // x ∈ a} => ZFSet.pair i.val (f i.val)

theorem graph_mem_iff : z ∈ graph a f ↔ ∃ i ∈ a, ZFSet.pair i (f i) = z := by
  rw [graph,ZFSet.mem_range]
  exact ⟨fun ⟨j,e⟩ => ⟨_,j.property,e⟩,fun ⟨j,hj,e⟩ => ⟨⟨j,hj⟩,e⟩⟩

@[simp] theorem pair_mem_graph : ZFSet.pair i y ∈ graph a f ↔ i ∈ a ∧ f i = y := by
  simp [graph_mem_iff]

theorem graph.fn (a : V) (f : V → V) : Functional (graph a f) :=
  fun _ _ _ hx hy => (pair_mem_graph.mp hx).2.symm.trans (pair_mem_graph.mp hy).2

theorem graph.apply (f : V → V) (hi : i ∈ a) : applyGraph (graph a f) i = f i :=
  (graph.fn a f).apply_eq (pair_mem_graph.mpr ⟨hi,rfl⟩)

theorem graph.congr {g : V → V} (e : ∀ i ∈ a, f i = g i) : graph a f = graph a g := by
  ext z
  rw [graph_mem_iff,graph_mem_iff]
  exact exists_congr fun i => and_congr_right fun hi => by rw [e i hi]

/-- Restrict the pairs of a candidate history to keys below the new key.
An explicit test on all elements excludes stray, non-pair entries. -/
private def Cut (M : Set V) (a T U : V) : Prop :=
  ∀ z ∈ M, z ∈ U ↔ ∃ i ∈ a, ∃ y ∈ M, ZFSet.pair i y = z ∧ ZFSet.pair i y ∈ T

private def History (M : Set V) (P : V → V → V → Prop) (a T : V) : Prop :=
  Cut M a T T ∧ ∀ i ∈ a, ∀ y ∈ M, ZFSet.pair i y ∈ T ↔ ∃ U ∈ M, Cut M i T U ∧ P i U y

private def Entry (M : Set V) (P : V → V → V → Prop) (i z : V) : Prop :=
  ∃ y ∈ M, ZFSet.pair i y = z ∧ ∃ T ∈ M, History M P i T ∧ P i T y

private theorem cut_def (h : TransitiveZF M) {k : ℕ} {a t u : Env k → V}
    (ha : Term M a) (ht : Term M t) (hu : Term M u) :
    Definable M fun v => Cut M (a v) (t v) (u v) := by
  unfold Cut
  apply allValue
  have z := first M k
  apply (z.mem hu.weaken).iff
  apply bex h ha.weaken
  apply exValue
  have p := (first M (k+1)).weaken.pair (first M (k+2)) h
  exact (p.eq z.weaken.weaken).and (p.mem ht.weaken.weaken.weaken)

private theorem history_def (h : TransitiveZF M)
    (d : Definable M fun v : Env 3 => P (v 0) (v 1) (v 2))
    {k : ℕ} {a t : Env k → V} (ha : Term M a) (ht : Term M t) :
    Definable M fun v => History M P (a v) (t v) := by
  unfold History
  apply (cut_def h ha ht ht).and
  apply ball h ha
  apply allValue
  have i := (first M k).weaken
  apply (ht.weaken.weaken.relation i (first M (k+1)) h).iff
  apply exValue
  exact (cut_def h i.weaken ht.weaken.weaken.weaken (first M (k+2))).and
    (d.reindex (Fin.cons (2 : Fin (k+3)) (Fin.cons 0 (fun _ : Fin 1 => 1))))

private theorem entry_def (h : TransitiveZF M)
    (d : Definable M fun v : Env 3 => P (v 0) (v 1) (v 2)) :
    Definable M fun v : Env 2 => Entry M P (v 1) (v 0) := by
  unfold Entry
  apply exValue
  have i := (first M 0).weaken.weaken
  apply ((i.pair (first M 2) h).eq (first M 1).weaken).and
  apply exValue
  exact (history_def h d i.weaken (first M 3)).and
    (d.reindex (Fin.cons (3 : Fin 4) (Fin.cons 0 (fun _ : Fin 1 => 1))))

/-- Single-valuedness is required only on sets belonging to the model. -/
def SingleValued (M : Set V) (P : V → V → V → Prop) : Prop :=
  ∀ i ∈ M, ∀ T ∈ M, ∀ y ∈ M, ∀ z ∈ M, P i T y → P i T z → y = z

private theorem cut_iff (h : TransitiveZF M) {T U : V} (mu : U ∈ M)
    (mg : graph a f ∈ M) (mf : ∀ j ∈ a, f j ∈ M)
    (agree : ∀ j ∈ a, ∀ y ∈ M, ZFSet.pair j y ∈ T ↔ f j = y) :
    Cut M a T U ↔ U = graph a f := by
  have eq (z : V) :
      (∃ j ∈ a, ∃ y ∈ M, ZFSet.pair j y = z ∧ ZFSet.pair j y ∈ T) ↔ z ∈ graph a f := by
    rw [graph_mem_iff]
    constructor
    · rintro ⟨j,hj,y,my,rfl,p⟩
      exact ⟨j,hj,by rw [(agree j hj y my).mp p]⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j,hj,_,mf j hj,rfl,(agree j hj _ (mf j hj)).mpr rfl⟩
  exact ⟨fun c => h.extensionality mu mg (fun z mz => (c z mz).trans (eq z)),
    fun e z _ => by rw [e,eq z]⟩

private theorem history_iff (h : TransitiveZF M) (single : SingleValued M P)
    (ma : a ∈ M) (oa : a.IsOrdinal) {T : V} (mt : T ∈ M)
    (mg : graph a f ∈ M) (prev : ∀ j ∈ a, graph j f ∈ M)
    (mf : ∀ j ∈ a, f j ∈ M) (rule : ∀ j ∈ a, P j (graph j f) (f j)) :
    History M P a T ↔ T = graph a f := by
  have step (i) (hi : i ∈ a)
      (agree : ∀ j ∈ i, ∀ y ∈ M, ZFSet.pair j y ∈ T ↔ f j = y) (y) (my : y ∈ M) :
      (∃ U ∈ M, Cut M i T U ∧ P i U y) ↔ f i = y := by
    have m (j) (hj : j ∈ i) := mf j (oa.subset_of_mem hi hj)
    constructor
    · rintro ⟨U,mu,c,p⟩
      rw [(cut_iff h mu (prev i hi) m agree).mp c] at p
      exact single i (h.transitive ma hi) _ (prev i hi) _ (mf i hi) y my (rule i hi) p
    · rintro rfl
      exact ⟨_,prev i hi,(cut_iff h (prev i hi) (prev i hi) m agree).mpr rfl,rule i hi⟩
  constructor
  · intro cert
    apply (cut_iff h mt mg mf ?_).mp cert.1
    intro i
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro hi y my
      exact (cert.2 i hi y my).trans
        (step i hi (fun j hj => ih j hj (oa.subset_of_mem hi hj)) y my)
  · intro e
    have agree (j) (hj : j ∈ a) (y) (_ : y ∈ M) : ZFSet.pair j y ∈ T ↔ f j = y := by
      rw [e,pair_mem_graph,and_iff_right hj]
    refine ⟨(cut_iff h mt mg mf agree).mpr e,fun i hi y my => (agree i hi y my).trans ?_⟩
    exact (step i hi (fun j hj => agree j (oa.subset_of_mem hi hj)) y my).symm

/-- Reconstruct any solution with internal values. The rule need not be
defined on histories other than those actually encountered. -/
theorem graph_mem (h : TransitiveZF M) (mk : K ∈ M) (ok : K.IsOrdinal)
    (d : Definable M fun v : Env 3 => P (v 0) (v 1) (v 2)) (single : SingleValued M P)
    (mf : ∀ i ∈ K, f i ∈ M) (rule : ∀ i ∈ K, P i (graph i f) (f i)) :
    graph K f ∈ M := by
  induction K using ZFSet.inductionOn with
  | _ K ih =>
    have mg (i) (hi : i ∈ K) : graph i f ∈ M :=
      ih i hi (h.transitive mk hi) (ok.mem hi) (fun j e => mf j (ok.subset_of_mem hi e))
        (fun j e => rule j (ok.subset_of_mem hi e))
    have eq (i) (hi : i ∈ K) (z) : Entry M P i z ↔ ZFSet.pair i (f i) = z := by
      have cert {T} (mt : T ∈ M) := history_iff h single (h.transitive mk hi) (ok.mem hi) mt
        (mg i hi) (fun j hj => mg j (ok.subset_of_mem hi hj))
        (fun j hj => mf j (ok.subset_of_mem hi hj)) (fun j hj => rule j (ok.subset_of_mem hi hj))
      constructor
      · rintro ⟨y,my,rfl,T,mt,hist,p⟩
        obtain rfl := (cert mt).mp hist
        rw [single _ (h.transitive mk hi) _ (mg i hi) _ (mf i hi) _ my (rule i hi) p]
      · rintro rfl
        exact ⟨_,mf i hi,rfl,_,mg i hi,(cert (mg i hi)).mpr rfl,rule i hi⟩
    have mp (i) (hi : i ∈ K) := ordered_mem h (h.transitive mk hi) (mf i hi)
    obtain ⟨T,mt,et⟩ := (entry_def h d).replace h mk (by
      intro i hi
      exact ⟨_,⟨mp i hi,(eq i hi _).mpr rfl⟩,fun _ e => ((eq i hi _).mp e.2).symm⟩)
    have e : T = graph K f := by
      ext z
      rw [et,graph_mem_iff]
      constructor
      · rintro ⟨_,i,hi,g⟩
        exact ⟨i,hi,(eq i hi z).mp g⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨mp i hi,i,hi,(eq i hi _).mpr rfl⟩
    exact e ▸ mt

open scoped Classical in
private noncomputable def nextValue (M : Set V) (P : V → V → V → Prop) (i T : V) :=
  if e : ∃ y ∈ M, P i T y then e.choose else ∅

private noncomputable def iterate (M : Set V) (P : V → V → V → Prop) : V → V :=
  ZFSet.mem_wf.fix fun i ih => nextValue M P i
    (ZFSet.range fun j : {x : V // x ∈ i} => ZFSet.pair j.val (ih j.val j.property))

private theorem iterate_eq (M : Set V) (P : V → V → V → Prop) (i : V) :
    iterate M P i = nextValue M P i (graph i (iterate M P)) := by
  unfold iterate
  rw [WellFounded.fix_eq]
  rfl

/-- A definable total single-valued rule admits a solution whose complete
history belongs to the model. No choice axiom in the model is required. -/
theorem recursion (h : TransitiveZF M) (mk : K ∈ M) (ok : K.IsOrdinal)
    (d : Definable M fun v : Env 3 => P (v 0) (v 1) (v 2))
    (total : ∀ i ∈ M, ∀ T ∈ M, ∃! y, y ∈ M ∧ P i T y) :
    ∃ f : V → V, graph K f ∈ M ∧ ∀ i ∈ K, P i (graph i f) (f i) := by
  have single : SingleValued M P := fun i mi T mt _ my _ mz p q =>
    (total i mi T mt).unique ⟨my,p⟩ ⟨mz,q⟩
  let f := iterate M P
  have step (a : V) (ma : a ∈ M) (oa : a.IsOrdinal) :
      f a ∈ M ∧ P a (graph a f) (f a) := by
    induction a using ZFSet.inductionOn with
    | _ a ih =>
      have earlier (i) (hi : i ∈ a) := ih i hi (h.transitive ma hi) (oa.mem hi)
      have mg := graph_mem h ma oa d single (f := f)
        (fun i hi => (earlier i hi).1) (fun i hi => (earlier i hi).2)
      have ex := (total a ma _ mg).exists
      have eq : f a = ex.choose := (iterate_eq M P a).trans (dite_eq_left ex)
      rw [eq]
      exact ex.choose_spec
  have solution (i) (hi : i ∈ K) := step i (h.transitive mk hi) (ok.mem hi)
  exact ⟨f,graph_mem h mk ok d single (fun i hi => (solution i hi).1)
    (fun i hi => (solution i hi).2),fun i hi => (solution i hi).2⟩

end Idempotent_Ultrafilters.Universe.Tower
