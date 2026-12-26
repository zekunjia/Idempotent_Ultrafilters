module

public import Idempotent_Ultrafilters.UniverseLogic

/-! # Definable images and application of functions coded by sets of pairs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open Set ForcingName

variable {M : Set V} {n : ℕ}

/-- In the de Bruijn convention the output occupies the first position. -/
def args (x y : V) : Fin 2 → V := Fin.cons y (fun _ : Fin 1 => x)

theorem Definable.replace {R : (Fin 2 → V) → Prop} (h : Definable M R)
    (hM : TransitiveZF M) {x : V} (hx : x ∈ M)
    (hu : ∀ a ∈ x, ∃! b, b ∈ M ∧ R (args a b)) :
    ∃ y ∈ M, ∀ b, b ∈ y ↔ b ∈ M ∧ ∃ a ∈ x, R (args a b) := by
  obtain ⟨k,c,hc,φ,hφ⟩ := h
  let idx : Fin (2+k) → Fin (k+2) :=
    Fin.append (Fin.cons 0 (fun _ : Fin 1 => 1)) (fun i : Fin k => i.succ.succ)
  have harg (a b : V) : ForcingName.bind a b c ∘ idx = Fin.append (args a b) c := by
    funext i
    cases i using Fin.addCases with
    | left j => cases j using Fin.cases <;> simp [idx,ForcingName.bind,args]
    | right j => simp [idx,ForcingName.bind]
  have equiv (a) (ha : a ∈ x) (b) (hb : b ∈ M) :
      Graph M (subst φ idx) c a b ↔ R (args a b) := by
    rw [Graph,sat_subst,harg]
    exact (hφ _ (Definable.cons_mem hb (fun _ => hM.transitive hx ha))).symm
  have huniq (a) (ha : a ∈ x) : ∃! b, b ∈ M ∧ Graph M (subst φ idx) c a b := by
    obtain ⟨b,⟨hb,hR⟩,h⟩ := hu a ha
    exact ⟨b,⟨hb,(equiv a ha b hb).mpr hR⟩,
      fun d hd => h d ⟨hd.1,(equiv a ha d hd.1).mp hd.2⟩⟩
  obtain ⟨y,hy,he⟩ := hM.replaces k (subst φ idx) c hc x hx huniq
  refine ⟨y,hy,fun b => (he b).trans (and_congr_right fun hb => ?_)⟩
  exact exists_congr fun a => and_congr_right fun ha => equiv a ha b hb

namespace Term

theorem image {f : (Fin 1 → V) → V} (hf : Term M f)
    (hM : TransitiveZF M) {x : V} (hx : x ∈ M) :
    ∃ y ∈ M, ∀ b, b ∈ y ↔ ∃ a ∈ x, f (fun _ => a) = b := by
  have hc (a) (ha : a ∈ x) := hf.closed (fun _ => a) (fun _ => hM.transitive hx ha)
  have h (a) (ha : a ∈ x) : ∃! b, b ∈ M ∧ args a b 0 = f (Fin.tail (args a b)) := by
    simp only [args,Fin.cons_zero,Fin.tail_cons]
    exact ⟨_,⟨hc a ha,rfl⟩,fun _ he => he.2⟩
  obtain ⟨y,hy,he⟩ := hf.graph.replace hM hx h
  refine ⟨y,hy,fun b => ?_⟩
  simp only [he,args,Fin.cons_zero,Fin.tail_cons]
  constructor
  · rintro ⟨_,a,ha,hb⟩
    exact ⟨a,ha,hb.symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨hc a ha,a,ha,rfl⟩

/-- Restricting a definable map to a set in the model gives a coded
function in the model. -/
theorem graph_mem {f : (Fin 1 → V) → V} (hf : Term M f)
    (hM : TransitiveZF M) {x : V} (hx : x ∈ M) :
    ∃ g ∈ M, ∀ z, z ∈ g ↔ ∃ a ∈ x, ZFSet.pair a (f (fun _ => a)) = z :=
  ((Term.var M (0 : Fin 1)).pair hf hM).image hM hx

theorem relation {f g r : (Fin n → V) → V} (hr : Term M r)
    (hf : Term M f) (hg : Term M g) (hM : TransitiveZF M) :
    Definable M (fun v => ZFSet.pair (f v) (g v) ∈ r v) :=
  (hf.pair hg hM).mem hr

end Term

/-- A graph need only be single valued on its actual domain. -/
def Functional (r : V) :=
  ∀ ⦃x y z : V⦄, ZFSet.pair x y ∈ r → ZFSet.pair x z ∈ r → y = z

open scoped Classical in
noncomputable def applyGraph (r x : V) : V :=
  if h : ∃ y, ZFSet.pair x y ∈ r then h.choose else ∅

theorem pair_value_mem (hM : TransitiveZF M) {r x y : V} (hr : r ∈ M)
    (he : ZFSet.pair x y ∈ r) : y ∈ M := by
  have hxy : ({x,y} : V) ∈ M :=
    hM.transitive (hM.transitive hr he) (ZFSet.mem_pair.mpr (Or.inr rfl))
  exact hM.transitive hxy (ZFSet.mem_pair.mpr (Or.inr rfl))

theorem applyGraph_mem (hM : TransitiveZF M) {r x : V} (hr : r ∈ M) :
    applyGraph r x ∈ M := by
  unfold applyGraph
  split
  · rename_i h
    exact pair_value_mem hM hr h.choose_spec
  · exact hM.empty

theorem Functional.apply_eq {r x y : V} (h : Functional r) (he : ZFSet.pair x y ∈ r) :
    applyGraph r x = y := by
  have hh : ∃ z, ZFSet.pair x z ∈ r := ⟨y,he⟩
  rw [applyGraph,dite_eq_left hh]
  exact h hh.choose_spec he

theorem Term.app {f r : (Fin n → V) → V} (hr : Term M r) (hf : Term M f)
    (hM : TransitiveZF M) (hu : ∀ v, (∀ i, v i ∈ M) → Functional (r v)) :
    Term M (fun v => applyGraph (r v) (f v)) := by
  refine ⟨fun v hv => applyGraph_mem hM (hr.closed v hv),?_⟩
  have h := (hr.reindex Fin.succ).relation (hf.reindex Fin.succ)
    (Term.var M (0 : Fin (n+1))) hM
  have he := (Term.var M (0 : Fin (n+1))).eq (Term.param hM.empty)
  apply (h.or (he.and (h.ex.neg.reindex Fin.succ))).congr
  intro v hv
  have hs : ∀ i, (v ∘ Fin.succ) i ∈ M := fun _ => hv _
  have hh := hr.closed _ hs
  have ht := hu _ hs
  have e (y : V) : (Fin.cons y (v ∘ Fin.succ) : Fin (n+1) → V) ∘ Fin.succ =
      v ∘ Fin.succ := by ext; simp
  simp only [e,Fin.cons_zero]
  change _ ↔ v 0 = applyGraph (r (v ∘ Fin.succ)) (f (v ∘ Fin.succ))
  by_cases hp : ∃ y, ZFSet.pair (f (v ∘ Fin.succ)) y ∈ r (v ∘ Fin.succ)
  · obtain ⟨y,hy⟩ := hp
    rw [ht.apply_eq hy]
    constructor
    · rintro (h0 | ⟨_,hn⟩)
      · exact ht h0 hy
      · exact (hn ⟨y,pair_value_mem hM hh hy,hy⟩).elim
    · intro h0
      exact Or.inl (h0.symm ▸ hy)
  · rw [applyGraph,dite_eq_right hp]
    constructor
    · exact fun h0 => (h0.resolve_left (fun hx => hp ⟨_,hx⟩)).1
    · exact fun h0 => Or.inr ⟨h0,fun ⟨y,_,hy⟩ => hp ⟨y,hy⟩⟩

end Idempotent_Ultrafilters.Universe
