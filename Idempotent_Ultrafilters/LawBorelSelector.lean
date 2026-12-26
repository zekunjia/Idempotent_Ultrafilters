module

public import Idempotent_Ultrafilters.LawBorelGeneric
public import Idempotent_Ultrafilters.LawReflectBundle

/-!
# Selecting a sample coordinate for every forcing condition

A constant copy of the zeroth column tests the whole event, including
when that column was selected by an enumeration external to the ground.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll

open ForcingName Set Words MeasureTheory Filter

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} {d : System N W v R}
  (l : d.ListAll) {p : ℕ → d.stage.P}

set_option synthInstance.maxSize 512

theorem condition_selector (h : TransitiveZF W) (inc : N ⊆ W)
    (mp : omegaGraph (fun j => d.stage.site.code (p j)) ∈ W) :
    ∃ f, MapCode W f ∧ ∀ j m,
      row N (coords N d.H) (l.pos (f j)).val m = d.stage.site.code (p j) := by
  let a (i : ℕ) := row N (coords N d.H) (l.pos i).val 0
  have ma : omegaGraph a ∈ W :=
    Endomap.outer_sequence d.model h inc d.labels_mem
      (u := fun u => row N (coords N d.H) u 0)
      (fun t => row_term d.model (Term.param (coords_mem d.model d.universe_mem)) t
        (m := fun _ => 0) (Term.param (nat_mem_model d.model 0)))
      (l.available_pos h inc) (fun i => (l.pos i).property)
  let E (j i : ℕ) := a i = d.stage.site.code (p j)
  have e : Diagonal.BinaryTest W E :=
    fun hi hj => (Diagonal.term h ma hj).eq (Diagonal.term h mp hi)
  have total (j) : ∃ i, E j i := by
    have ep := (d.observed (p j)).event
    obtain ⟨u,mu,eq⟩ := rows_exact d.model d.choice d.universe_mem d.hered d.labels_mem d.charge
      d.full (fun _ => d.stage.site.code (p j)) (constant_mem d.model ep.1) (fun _ => ep)
    obtain ⟨i,ei⟩ := l.onto (origin d.model,⟨u,mu⟩)
    refine ⟨i,?_⟩
    unfold E a
    rw [pos,ei]
    exact (d.origin_eq ⟨u,mu⟩ 0).trans (eq 0)
  let f := fun j => l.address (Bases.cell (Diagonal.pick total j) 0)
  have mf : Unary W f := by
    intro k j hj
    have i := Diagonal.least h e total hj
    exact apply_number h (f := l.address) (l.index h inc)
      (numbered h i (b := fun _ => 0) (Term.param (nat_mem_model h 0)))
  exact ⟨f,mf.graph_mem h,fun j m => (l.located (Diagonal.pick total j) 0 m).trans
    (Diagonal.pick_spec total j)⟩

theorem selector_hits (h : TransitiveZF W) (inc : N ⊆ W)
    (hm : N.Countable) (hu : univ ∈ v)
    (mp : omegaGraph (fun j => d.stage.site.code (p j)) ∈ W) :
    ∃ g, MapCode W g ∧ ∀ᵐ y ∂d.law.toMeasure, ∀ i,
      g i ∈ Rel.Profile.Tag.raw (sample numbers.toEmbedding l.pos y) ↔ p i ∈ d.filter y := by
  obtain ⟨f,mf,eq⟩ := l.condition_selector h inc mp
  have mg : Unary W fun i => f i + f i + 1 := by
    intro k i hi
    have a := apply_number h (f := f) mf hi
    exact (plus h a a).succ h
  refine ⟨_,mg.graph_mem h,?_⟩
  filter_upwards [d.generic hm,d.agreement hm hu,d.chart_hits hm] with y gen ok obs
  obtain ⟨Y,_,inf,ag⟩ := ok
  intro i
  let a := l.pos (f i)
  obtain ⟨b,bh⟩ := ag a
  obtain ⟨m,bm,my⟩ := Diagonal.high inf b
  have er := Set.ext_iff.mp (obs.2 a).2 m
  change y (.inr (a,some m)) = true ↔
    d.stage.Hit (d.filter y) (row N (coords N d.H) (l.pos (f i)).val m) at er
  rw [eq,d.stage.hit_code gen (p i)] at er
  rw [Rel.Profile.Tag.odd_bit]
  exact (iff_of_eq (congrArg (· = true) (bh m my bm).symm)).trans er

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System.ListAll
