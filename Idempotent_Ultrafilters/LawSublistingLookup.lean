module

public import Idempotent_Ultrafilters.LawSublistingDigits
public import Idempotent_Ultrafilters.LawGroundTree

/-! # Looking up ground trees from an outer sequence of path codes

Each term is presented by paths and Borel labels in the smaller
model. The sequence of these codes only needs to exist in the outer
model. Lookup uses equality of three numerical tables, not a test for
extensional equality of Borel functions.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Words Law.Orbit Filter
open Law (Sample JointFinite)

variable {C L : Listing} {f : ℕ → ℕ} {ν : ProbabilityMeasure Sample}
    {π : ProbabilityMeasure Triple} {A : Mask} {X : Set ℕ}


namespace Circuit.Position.Library

open Layout Ground
open scoped Classical

variable {N W : Set V} {t : ℕ → Law.Term} {F : ℕ → External.Family}

private theorem layout_equal {P Q : Layout N} :
    P.shape.raw = Q.shape.raw ∧ P.tests.raw = Q.tests.raw ∧ P.directory.raw = Q.directory.raw
      ↔ P = Q := by
  obtain ⟨a,b,c⟩ := P
  obtain ⟨x,y,z⟩ := Q
  constructor
  · rintro ⟨e,r,u⟩
    have hx : a = x := Program.raw_inj e
    have hy : b = y := Program.raw_inj r
    have hz : c = z := Program.raw_inj u
    rw [hx,hy,hz]
  · rintro e
    cases e
    exact ⟨rfl,rfl,rfl⟩

variable (a : Library N W) (w : TransitiveZF W)

include w in
theorem lookup (g : ℕ → Layout N) (s : omegaGraph (fun n => (g n).shape.raw) ∈ W)
    (b : omegaGraph (fun n => (g n).tests.raw) ∈ W)
    (d : omegaGraph (fun n => (g n).directory.raw) ∈ W) :
    ∃ p, MapCode W p ∧ ∀ i, a.row (p i) = g i := by
  let P (i r : ℕ) := a.row r = g i
  have ex : ∀ i, ∃ r, P i r := fun i => a.onto (g i)
  refine ⟨_,?_,Diagonal.pick_spec ex⟩
  have test : Diagonal.BinaryTest W P := by
    intro k i r hi hr
    apply (((Graft.array w a.shapes hr).eq (Graft.array w s hi)).and
      (((Graft.array w a.tests hr).eq (Graft.array w b hi)).and
        ((Graft.array w a.directories hr).eq (Graft.array w d hi)))).congr
    exact fun _ _ => layout_equal
  have m : Unary W (Diagonal.pick ex) := Diagonal.least w test ex
  exact m.graph_mem w

include w in
theorem addresses (h : TransitiveZF N) (l : Lists (a.point h) L)
    (c : ∀ i, Coded N (t i) (F i))
    (paths : omegaGraph (fun n => real (Ground.domain (t n))) ∈ W)
    (values : omegaGraph (fun n => labels (F n)) ∈ W) :
    ∃ p, MapCode W p ∧ ∀ i, L.term (p i) = t i := by
  let g (n) := compile h (c n)
  have x := ((Universe.first W 0).num w).lift.lift
  have y := ((Universe.first W 1).num w).lift
  have z := (Universe.first W 2).num w
  have s : omegaGraph (fun n => (g n).shape.raw) ∈ W := by
    apply omegaGraph_of_term w
    apply Term.graph_by w
    apply Term.graph_by w
    exact shape_num w (t := fun v => t (num (drop (drop v) 0))) (Graft.array w paths x) y z
  have b : omegaGraph (fun n => (g n).tests.raw) ∈ W := by
    apply omegaGraph_of_term w
    apply Term.graph_by w
    apply Term.graph_by w
    exact matrix_num w (f := fun v => F (num (drop (drop v) 0))) (Graft.array w values x) y z
  have d : omegaGraph (fun n => (g n).directory.raw) ∈ W :=
    omegaGraph_of_term w (Term.param (table w External.directoryMatrix (dir_num w)))
  obtain ⟨p,mp,e⟩ := a.lookup w g s b d
  refine ⟨fun i => addr (p i) 1 0,?_,?_⟩
  · apply omegaGraph_of_term w
    exact pair_term w (i := fun v => p (num (v 0))) (Graft.array w mp ((Universe.first W 0).num w))
      (Layout.constant w (Nat.pair 1 0))
  · intro i
    have u : (a.row (p i)).live 0 := (a.row (p i)).shape.root
    rw [l.eq,a.term_at h (p i) 1 0 u,ite_eq_right one_ne_zero,e]
    exact (exact_root h (c i)).2

end Circuit.Position.Library

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
