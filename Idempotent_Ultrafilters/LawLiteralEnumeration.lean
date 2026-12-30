module

public import Idempotent_Ultrafilters.LawLiteralDirect
public import Idempotent_Ultrafilters.LawLiteralCompile
public import Idempotent_Ultrafilters.LawLiteralBelow

/-! # A numerical address for each node of every ground layout -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set MeasureTheory Filter Words Law.Orbit Circuit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

namespace Circuit.Position

variable (h : TransitiveZF N)

structure Library (N W : Set V) where
  row : ℕ → Layout N
  shapes : omegaGraph (fun i => (row i).shape.raw) ∈ W
  tests : omegaGraph (fun i => (row i).tests.raw) ∈ W
  directories : omegaGraph (fun i => (row i).directory.raw) ∈ W
  onto : Function.Surjective row

open Layout

theorem library (w : TransitiveZF W) (p : ℕ → Program N)
    (mp : omegaGraph (fun i => (p i).raw) ∈ W) (onto : Function.Surjective p) :
    Nonempty (Library N W) := by
  let A (i : ℕ) : Layout N :=
    ⟨p i.unpair.1,p i.unpair.2.unpair.1,p i.unpair.2.unpair.2⟩
  have a := split_term w ((first W 0).num w)
  have b := split_term w a.2
  refine ⟨A,?_,?_,?_,?_⟩
  · apply omegaGraph_of_term w
    simpa only [A,readAt_graph] using (Term.param mp).readAt a.1 w
  · apply omegaGraph_of_term w
    simpa only [A,readAt_graph] using (Term.param mp).readAt b.1 w
  · apply omegaGraph_of_term w
    simpa only [A,readAt_graph] using (Term.param mp).readAt b.2 w
  · rintro ⟨s,t,d⟩
    obtain ⟨i,rfl⟩ := onto s
    obtain ⟨j,rfl⟩ := onto t
    obtain ⟨k,rfl⟩ := onto d
    exact ⟨Nat.pair i (Nat.pair j k),by simp [A]⟩

namespace Library

variable (a : Library N W)

noncomputable def active (L : Layout N) (i : ℕ) := if L.live i then i else 0

theorem live_active (L : Layout N) (i : ℕ) : L.live (active L i) := by
  unfold active
  split
  · assumption
  · exact L.shape.root

noncomputable def atLive (L : Layout N) (b i : ℕ) (x : L.live i) : Position N :=
  if b = 0 then ⟨L.shape,i,x,.native⟩
  else ⟨L.program h,_,(L.compiles h).query _ x,.literal L _ x (L.compiles h) rfl⟩

noncomputable def atNode (L : Layout N) (b i : ℕ) : Position N :=
  atLive h L b (active L i) (live_active L i)

theorem at_live (L : Layout N) (b i : ℕ) (x : L.live i) :
    atNode h L b i = atLive h L b i x := by
  have e : active L i = i := ite_eq_left x
  unfold atNode
  generalize_proofs y
  revert y
  rw [e]
  intro
  rfl

def addr (r b i : ℕ) := Nat.pair r (Nat.pair b i)

noncomputable def point (j : ℕ) :=
  atNode h (a.row j.unpair.1) j.unpair.2.unpair.1 j.unpair.2.unpair.2

theorem point_addr (r b i : ℕ) : a.point h (addr r b i) = atNode h (a.row r) b i := by
  simp [point,addr]

noncomputable def nextAt (L : Layout N) (r b i n : ℕ) : Option ℕ :=
  if b = 0 then
    if L.shape.below (active L i) n then some (addr r b n) else none
  else
    if L.live (L.target (active L i) n)
      then some (addr r b (L.target (active L i) n)) else none

noncomputable def index (j n : ℕ) :=
  nextAt (a.row j.unpair.1) j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2 n

theorem next_at (r b i n : ℕ) :
    (nextAt (a.row r) r b i n).map (a.point h) = (atNode h (a.row r) b i).child n := by
  by_cases t : b = 0
  · simp only [nextAt,atNode,atLive,t,ite_true,child]
    split
    · rename_i x
      have u : (a.row r).live n := x.2
      rw [Option.map_some,point_addr,at_live _ _ _ _ u,atLive,ite_eq_left rfl]
    · rfl
  · simp only [nextAt,atNode,atLive,t,ite_false,child]
    split
    · rename_i x
      rw [Option.map_some,point_addr,at_live _ _ _ _ x,atLive,ite_eq_right t]
    · rfl

theorem next (j n : ℕ) :
    (a.index j n).map (a.point h) = (a.point h j).child n :=
  a.next_at h _ _ _ _

theorem term_at (r b i : ℕ) (q : (a.row r).live i) :
    (a.point h (addr r b i)).term =
      if b = 0 then (a.row r).shape.tree i else (a.row r).tree i := by
  rw [point_addr,at_live _ _ _ _ q,atLive]
  split <;> rfl

end Library

end Circuit.Position

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
