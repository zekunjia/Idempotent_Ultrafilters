module

public import Idempotent_Ultrafilters.MassBoundCoded
public import Idempotent_Ultrafilters.LawExtraCollapse

/-! # Transfer of finite checks for an arbitrary internal registry -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger

open ForcingName Set Track Sample.MenuTable Collapse

variable {M N D : Set V} {K : V} {G : Set (Collapse.P K)} {B : V}
  {v : Mixed.Family} {R X A : Set ℕ} {s : ℕ → V}

theorem reflect_checks (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (r : BranchReflection N v R) (m : Intermediate e h G N)
    (sub : N ⊆ (site h e.height).ext G) (mb : B ∈ N) {P : V} (mp : P ∈ N)
    (solve : ∀ Y ∈ v, ∀ t, omegaGraph t ∈ N → (∀ i, leftPart (t i) ∈ B) →
      ∃ u, ∀ n, check (masks N) P n Y t u)
    (ms : omegaGraph s ∈ (site h e.height).ext G) (hs : ∀ i, s i ∈ B)
    (ha : A ∈ reals ((site h e.height).ext G))
    (hx : X ∈ reals ((site h e.height).ext G)) (sx : X ⊆ R) (xi : X.Infinite) :
    ∃ u, MapCode ((site h e.height).ext G) u ∧
      ∀ n, check (masks N) P n X (mark s A) u := by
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
  exact query_transfer e h hc hg r m.zf (m.base e.height) mu
    qd ql (finite_test (masks N) P) (check_coded m.zf (masks_mem m.zf) mp)
    (check_coded zf (sub (masks_mem m.zf)) (sub mp))
    (fun Y hy t mt a _ => solve Y hy t mt (side t a))
    hx sx xi (mark_mem zf ms ha) ut (fun _ => trivial)

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Ledger
