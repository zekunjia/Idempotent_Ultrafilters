module

public import Idempotent_Ultrafilters.InnerAxioms

/-! # Separation and replacement for the hereditary class -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Visible

variable {S : Set V}

theorem separates (hv : Visible M S) (h : TransitiveZF M) : Separate (inner M S) := by
  intro n φ a ha X hx
  let e (v : Env 1) : Env (n+1) := Fin.cons (v 0) a
  have he : ∀ i, Expr M S (fun v => e v i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact top M S 0
    | succ i => simpa only [e,Fin.cons_succ] using hull_expr (n := 1) (inner_hull (ha i))
  have hr := hv.relativize h φ he
  obtain ⟨Y,hy,ey⟩ := hr.forget.separate h (inner_sub hx)
  refine ⟨Y,hv.by_mem h hy ?_ (fun _ hz => inner_down hx ((ey _).mp hz).1),ey⟩
  exact (((top M S 0).mem (hull_expr (inner_hull hx))).and hr).congr (fun _ _ => (ey _).symm)

theorem replaces (hv : Visible M S) (h : TransitiveZF M) : Replaces (inner M S) := by
  intro n φ a ha X hx hfun
  let e (v : Env 2) : Env (n+2) := ForcingName.bind (v 1) (v 0) a
  have he : ∀ i, Expr M S (fun v => e v i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact top M S 1
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (top M S 0).weaken
      | succ i =>
        simpa only [e,ForcingName.bind,Fin.cons_succ] using hull_expr (n := 2) (inner_hull (ha i))
  have hr : Named M S (fun v : Env 2 =>
      v 0 ∈ inner M S ∧ Graph (inner M S) φ a (v 1) (v 0)) :=
    (hv.test h (top M S 1)).and (hv.relativize h φ he)
  have uniq (x) (hX : x ∈ X) :
      ∃! y, y ∈ M ∧ y ∈ inner M S ∧ Graph (inner M S) φ a x y := by
    obtain ⟨y,hy,hy'⟩ := hfun x hX
    exact ⟨y,⟨inner_sub hy.1,hy⟩,fun z hz => hy' z hz.2⟩
  obtain ⟨Y,hy,ey⟩ := hr.forget.replace h (inner_sub hx) uniq
  have desc (z : V) : z ∈ Y ↔ z ∈ inner M S ∧ ∃ x ∈ X, Graph (inner M S) φ a x z := by
    rw [ey]
    refine ⟨fun ⟨_,x,hs,hz,ht⟩ => ⟨hz,x,hs,ht⟩,?_⟩
    rintro ⟨hz,x,hs,ht⟩
    exact ⟨inner_sub hz,x,hs,hz,ht⟩
  refine ⟨Y,hv.by_mem h hy ?_ (fun _ hz => ((desc _).mp hz).1),desc⟩
  have x := hull_expr (n := 1) (inner_hull hx)
  have hgraph : Named M S (fun v : Env 2 => Graph (inner M S) φ a (v 0) (v 1)) :=
    (hv.relativize h φ he).reindex (Fin.cons (1 : Fin 2) (fun _ => 0))
  exact ((hv.test h (top M S 0)).and
    (x.someIn h (fun v t => Graph (inner M S) φ a t (v 0)) hgraph)).congr
      fun _ _ => (desc _).symm

theorem transitiveZF (hv : Visible M S) (h : TransitiveZF M)
    (hi : ZFSet.omega ∈ inner M S) : TransitiveZF (inner M S) :=
  ⟨inner_down,hi,fun _ hx _ hy => hv.pairing h hx hy,fun _ hx => hv.unions h hx,
    fun _ hx => hv.power h hx,hv.separates h,hv.replaces h⟩

end Visible

end Idempotent_Ultrafilters.Universe
