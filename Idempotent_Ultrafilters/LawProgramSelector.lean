module

public import Idempotent_Ultrafilters.LawProgramColumn
public import Idempotent_Ultrafilters.LawBorelSelector

/-!
# Addresses and generic selectors for complete listings

One ground relation recognizes constant rows up to null differences.
Its second argument may be either another row entry or a positive
forcing condition. The choices of addresses are made in the outer model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Complete

open ForcingName Set Words MeasureTheory Filter

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {d : System N W v R}
  {s : ℕ → Member d.B} {p : ℕ → d.stage.P}

set_option synthInstance.maxSize 512

def Reads (d : System N W v R) (a u : V) := ∀ n,
  let x := row N (coords N d.H) a n
  d.stage.site.refines x u ∧ d.stage.site.refines u x

theorem relation (d : System N W v R) :
    ∃ B ∈ N, ∀ a : Member d.B, ∀ u, d.stage.Event u →
      (ZFSet.pair a.val u ∈ B ↔ Reads d a.val u) := by
  have t : Definable N fun w : Env 2 => Reads d (w 0) (w 1) := by
    apply allNat d.model
    have m := Term.param (n := 3) (coords_mem d.model d.universe_mem)
    have x := row_term d.model m (first N 1).weaken ((first N 2).num d.model)
    have y := (Term.var N (1 : Fin 2)).weaken
    exact (d.stage.site.test x y).and (d.stage.site.test y x)
  obtain ⟨B,mB,e⟩ := relation_set d.model d.labels_mem d.events_mem (R := Reads d) t
  refine ⟨B,mB,fun a u hu => ?_⟩
  rw [e]
  constructor
  · rintro ⟨i,_,j,_,f,q⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp q
    exact f
  exact fun f => ⟨_,a.property,_,(d.mem_events u).mpr hu,f,rfl⟩

theorem address (q : d.Complete s) (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W) :
    ∃ f, MapCode W f ∧ ∀ i k, Copies d (s (f (Bases.cell i k))).val (s i).val k := by
  obtain ⟨B,mB,e⟩ := relation d
  let a (i : ℕ) := row N (coords N d.H) (s i).val
  have internal : Endomap N (fun u => omegaGraph (row N (coords N d.H) u)) := by
    intro k t ht
    apply Term.graph_by d.model
    exact row_term d.model (Term.param (coords_mem d.model d.universe_mem))
      ht.weaken ((first N k).num d.model)
  have ma : omegaGraph (fun i => omegaGraph (a i)) ∈ W :=
    Endomap.outer_sequence d.model h inc d.labels_mem
      (u := fun u => omegaGraph (row N (coords N d.H) u)) internal ms
      (fun i => (s i).property)
  let P (n j : ℕ) := ∀ i k, n = Bases.cell i k → ZFSet.pair (s j).val (a i k) ∈ B
  have t : Diagonal.BinaryTest W P := by
    intro k n j hn hj
    apply allNat h
    apply allNat h
    have i := ((first W k).num h).lift
    have u := (first W (k+1)).num h
    apply ((hn.lift.lift.eq (numbered h i u)).congr (Q := fun v =>
      n (drop (drop v)) = Bases.cell (num (drop v 0)) (num (v 0))) fun _ _ => nat_inj.eq_iff).imp
    have r := (Diagonal.term h ma i).readAt u h
    simp only [readAt_graph] at r
    exact (Term.param (inc mB)).relation (Diagonal.term h ms hj.lift.lift) r h
  have data (j i k) : ZFSet.pair (s j).val (a i k) ∈ B ↔ Copies d (s j).val (s i).val k :=
    e _ _ (Visible.row d (s i) k).event
  have total (n : ℕ) : ∃ j, P n j := by
    by_cases u : ∃ i k, n = Bases.cell i k
    · obtain ⟨i,k,rfl⟩ := u
      obtain ⟨j,c⟩ := q.copies_exists i k
      refine ⟨j,fun x y w => ?_⟩
      obtain ⟨rfl,rfl⟩ := Bases.cell_injective w
      exact (data j i k).mpr c
    exact ⟨0,fun i k w => (u ⟨i,k,w⟩).elim⟩
  have g : Unary W (Diagonal.pick total) := Diagonal.least h t total
  exact ⟨_,g.graph_mem h,fun i k =>
    (data _ i k).mp (Diagonal.pick_spec total _ i k rfl)⟩

theorem condition_selector (q : d.Complete s) (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (mp : omegaGraph (fun j => d.stage.site.code (p j)) ∈ W) :
    ∃ f, MapCode W f ∧ ∀ j, Reads d (s (f j)).val (d.stage.site.code (p j)) := by
  obtain ⟨B,mB,e⟩ := relation d
  let E (j i : ℕ) := ZFSet.pair (s i).val (d.stage.site.code (p j)) ∈ B
  have test : Diagonal.BinaryTest W E := fun hj hi =>
    (Term.param (inc mB)).relation (Diagonal.term h ms hi) (Diagonal.term h mp hj) h
  have total (j) : ∃ i, E j i := by
    have ep := (d.observed (p j)).event
    obtain ⟨u,mu,eq⟩ := rows_exact d.model d.choice d.universe_mem d.hered d.labels_mem d.charge
      d.full (fun _ => d.stage.site.code (p j)) (constant_mem d.model ep.1) (fun _ => ep)
    obtain ⟨i,ei⟩ := q ⟨u,mu⟩
    refine ⟨i,(e (s i) _ ep).mpr fun n => ?_⟩
    have r := (ei n).symm
    rw [eq n] at r
    have a := (Visible.row d (s i) n).event
    exact ⟨(below_iff d.model d.stage.alg d.stage.charge a.2 ep.2).mp r.1,
      (below_iff d.model d.stage.alg d.stage.charge ep.2 a.2).mp r.2⟩
  have g : Unary W (Diagonal.pick total) := Diagonal.least h test total
  exact ⟨_,g.graph_mem h,fun j =>
    (e _ _ (d.observed (p j)).event).mp (Diagonal.pick_spec total j)⟩

theorem selector_hits (q : d.Complete s) (h : TransitiveZF W) (inc : N ⊆ W)
    (ms : omegaGraph (fun i => (s i).val) ∈ W)
    (hm : N.Countable) (hu : univ ∈ v)
    (mp : omegaGraph (fun j => d.stage.site.code (p j)) ∈ W) :
    ∃ g, MapCode W g ∧ ∀ᵐ y ∂d.law.toMeasure, ∀ i,
      g i ∈ Rel.Profile.Tag.raw (sample numbers.toEmbedding s y) ↔ p i ∈ d.filter y := by
  obtain ⟨f,mf,eq⟩ := q.condition_selector h inc ms mp
  have mg : Unary W fun i => f i + f i + 1 := by
    intro k i hi
    have a := apply_number h (f := f) mf hi
    exact (plus h a a).succ h
  refine ⟨_,mg.graph_mem h,?_⟩
  filter_upwards [d.generic hm,d.agreement hm hu,d.chart_hits hm] with y gen ok obs
  obtain ⟨Y,_,inf,ag⟩ := ok
  intro i
  let a := s (f i)
  obtain ⟨b,bh⟩ := ag a
  obtain ⟨m,bm,my⟩ := Diagonal.high inf b
  have er := Set.ext_iff.mp (obs.2 a).2 m
  have x := (Visible.row d a m).event
  have u := (d.observed (p i)).event
  have l := (below_iff d.model d.stage.alg d.stage.charge x.2 u.2).mpr (eq i m).1
  have r := (below_iff d.model d.stage.alg d.stage.charge u.2 x.2).mpr (eq i m).2
  rw [Rel.Profile.Tag.odd_bit,← d.stage.hit_code gen (p i)]
  exact (iff_of_eq (congrArg (· = true) (bh m my bm).symm)).trans
    (er.trans ⟨fun t => t.mono x u l,fun t => t.mono u x r⟩)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.Complete
