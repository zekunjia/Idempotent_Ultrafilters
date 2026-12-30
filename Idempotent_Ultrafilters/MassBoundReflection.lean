module

public import Idempotent_Ultrafilters.MassBoundGround
public import Idempotent_Ultrafilters.LawExtraCollapse

/-! # A common sequence of return bounds for every finite approximation of an outer shift -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch

open ForcingName Set

open Demand Track Filter

variable {M N D : Set V} {K : V} {G : Set (Collapse.P K)} {H B : V}
  {w : V → ℝ} {v : Mixed.Family} {R X A : Set ℕ} {s : ℕ → V}

/-- Unlike the window endpoints, the internal shift may depend on the
length of the requested prefix. Labels may repeat in the sequence. -/
def Witness (N : Set V) (H B : V) (w : V → ℝ) (s : ℕ → V) (A X : Set ℕ) (u : ℕ → ℕ) :=
  ∀ l, ∃ J ∈ reals N, (∀ i < l, i ∈ J ↔ i ∈ A) ∧
    ∀ k < l, ∃ F U : V, FiniteV F ∧ F ⊆ ZFSet.prod (masks N) B ∧
      (∀ j < k, ZFSet.pair ∅ (s j) ∈ F ∧ ZFSet.pair (real J) (s j) ∈ F) ∧
      (∀ m ≤ u k, nat m ∈ U ↔ m ∈ X) ∧
      ∀ᶠ i in atTop, frac k k < w (trial N H F U k (u k) i)

open Sample.MenuTable
open scoped Classical

theorem read_witness {P : V} {u : ℕ → ℕ} (d : Book N H B w P)
    (ok : ∀ n, check (masks N) P n X (mark s A) u) : Witness N H B w s A X u := by
  intro l
  obtain ⟨g,hg,e,p⟩ := all_checks.mp ok l
  obtain ⟨J,rfl⟩ := subset_omega_iff.mp (mem_masks.mp hg).2
  refine ⟨J,(mem_masks.mp hg).1,fun i hi => ?_,fun k hk => ?_⟩
  · have a := e i hi
    by_cases m : i ∈ A <;> simpa [mark,rightPart_pair,nat_inj.eq_iff,m] using a
  obtain ⟨b,hb,kb,nb,c,x⟩ := p k hk
  obtain ⟨v,a⟩ := d.sound b hb
  refine ⟨tests (leftPart b),base (leftPart b),v.2.1,v.2.2.1,?_,x,?_⟩
  · simpa only [Covers,mark,leftPart_pair] using c
  simpa only [Paid,window,kb,nb] using a

open Collapse

theorem reflect_checks (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (r : BranchReflection N v R) (m : Intermediate e h G N)
    (sub : N ⊆ (site h e.height).ext G) (free : Mixed.FreeOn (reals N) v)
    (mh : H ∈ N) (mb : B ∈ N) (hw : Charge N (world N H) w)
    (good : Good N H (family v) B w)
    (ms : omegaGraph s ∈ (site h e.height).ext G) (hs : ∀ i, s i ∈ B)
    (ha : A ∈ reals ((site h e.height).ext G))
    (hx : X ∈ reals ((site h e.height).ext G)) (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ P, Book N H B w P ∧ ∃ u, MapCode ((site h e.height).ext G) u ∧
      ∀ n, check (masks N) P n X (mark s A) u := by
  obtain ⟨P,d⟩ := book_exists m.zf mh mb hw
  have zf := (site h e.height).generic_extension h hg
  have mu : ZFSet.prod B ZFSet.omega ∈ N :=
    ((Term.param mb).product (Term.param m.zf.infinity) m.zf).closed Fin.elim0
      (fun i => Fin.elim0 i)
  have ut (i : ℕ) : mark s A i ∈ ZFSet.prod B ZFSet.omega :=
    ZFSet.pair_mem_prod.mpr ⟨hs i,nat_mem_omega _⟩
  let q : Rule := fun _ _ _ => True
  have qd : Track.Internal N q := by
    intro k n x t hn _ _
    exact (hn.eq hn).congr fun _ _ => by simp [q]
  have ql : Track.Local q := fun _ _ _ _ _ _ _ => Iff.rfl
  have side (t : ℕ → V) (a : ∀ i, t i ∈ ZFSet.prod B ZFSet.omega) :
      ∀ i, leftPart (t i) ∈ B := by
    intro i
    obtain ⟨z,mz,y,_,b⟩ := ZFSet.mem_prod.mp (a i)
    rw [b,leftPart_pair]
    exact mz
  obtain ⟨u,mu',ok⟩ := query_transfer e h hc hg r m.zf (m.base e.height) mu
    qd ql (finite_test (masks N) P) (check_coded m.zf (masks_mem m.zf) d.inside)
    (check_coded zf (sub (masks_mem m.zf)) (sub d.inside))
    (fun Y hy t mt a _ => ground m.zf mb good d hy (free.subset hy) mt (side t a))
    hx sx xi (mark_mem zf ms ha) ut (fun _ => trivial)
  exact ⟨P,d,u,mu',ok⟩

theorem reflect (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (r : BranchReflection N v R) (m : Intermediate e h G N)
    (sub : N ⊆ (site h e.height).ext G) (free : Mixed.FreeOn (reals N) v)
    (mh : H ∈ N) (mb : B ∈ N) (hw : Charge N (world N H) w)
    (good : Good N H (family v) B w)
    (ms : omegaGraph s ∈ (site h e.height).ext G) (hs : ∀ i, s i ∈ B)
    (ha : A ∈ reals ((site h e.height).ext G))
    (hx : X ∈ reals ((site h e.height).ext G)) (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ u, MapCode ((site h e.height).ext G) u ∧ Witness N H B w s A X u := by
  obtain ⟨_,d,u,mu,ok⟩ := reflect_checks e h hc hg r m sub free mh mb hw good ms hs ha hx sx xi
  exact ⟨u,mu,read_witness d ok⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch
