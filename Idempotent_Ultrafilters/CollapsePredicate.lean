module

public import Idempotent_Ultrafilters.CollapsePredicateAtoms
public import Idempotent_Ultrafilters.HomogeneousTrace
public import Idempotent_Ultrafilters.CollapsePerm

/-!
# A single formula for homogeneous collapse truth

For a fixed formula the predicate saying that some collapse condition
forces it for the given ground arguments uses no hidden parameters. The
same defining formula works in every transitive model, and in a countable
ground the predicate coincides with truth in each generic extension.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

namespace Spec

theorem evaluate {k n : ℕ} (φ : Formula n)
    {p : World → Env k → V} {a : World → Env k → Env n} (hp : UTerm p)
    (ha : ∀ i, UTerm fun w v => a w v i) :
    Defn (fun w v => w.S.evaluate φ (a w v) (p w v)) := by
  induction φ generalizing k with
  | eq i j => exact equality hp (ha i) (ha j)
  | mem i j => exact membership hp (ha i) (ha j)
  | and φ ψ ih jh => exact (ih hp ha).and (jh hp ha)
  | neg φ ih =>
    unfold Site.evaluate
    apply ball carrier
    have q := top k
    exact (refines q hp.weaken).imp
      (ih (a := fun w v => a w (drop v)) q (fun i => (ha i).weaken)).neg
  | ex φ ih =>
    unfold Site.evaluate
    apply ball carrier
    let q := top k
    apply (refines q hp.weaken).imp
    apply bex carrier
    let r := top (k+1)
    apply (refines r q.weaken).and
    apply exValue
    apply ih (a := fun w (v : Env (k+3)) => Fin.cons (v 0) (a w (drop (drop (drop v))))) r.weaken
    intro i
    cases i using Fin.cases with
    | zero => exact top (k+2)
    | succ j => simpa only [Fin.cons_succ] using (ha j).weaken.weaken.weaken

theorem test {n : ℕ} (φ : Formula n) :
    Defn (fun w (v : Env n) => ∃ p ∈ w.S.carrier,
      w.S.evaluate φ (fun i => w.S.standard (v i)) p) := by
  apply bex carrier
  exact evaluate φ (top n) (fun i => standard (UTerm.var i).weaken)

end Spec

def possible (N : Set V) (K : V) (φ : Formula 2) (x y : V) :=
  ∃ (h : TransitiveZF N) (hk : K ∈ N), ∃ p ∈ (site h hk).carrier,
    (site h hk).evaluate φ (fun i => (site h hk).standard (args x y i)) p

variable {N : Set V} {K x y : V}

theorem possible_test (h : TransitiveZF N) (hk : K ∈ N) (φ : Formula 2) (x y : V) :
    possible N K φ x y ↔ ∃ p ∈ (site h hk).carrier,
      (site h hk).evaluate φ (fun i => (site h hk).standard (args x y i)) p :=
  ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨h,hk,e⟩⟩

theorem possible_formula (φ : Formula 2) :
    ∃ ψ : Formula 3, ∀ N, TransitiveZF N → ∀ K ∈ N, ∀ x ∈ N, ∀ y ∈ N,
      ψ.sat N (Fin.cons y (args K x)) ↔ possible N K φ x y := by
  obtain ⟨ψ,hψ⟩ := Spec.test φ
  refine ⟨ψ,fun N h K hk x hx y hy => ?_⟩
  have eq : Fin.append (args x y) (fun _ : Fin 1 => K) = Fin.cons y (args K x) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun l => ?_) j
    exact Fin.cases rfl (fun t => Fin.elim0 t) l
  rw [← eq,possible_test h hk]
  exact (hψ ⟨N,h,K,hk⟩ (args x y) (Definable.cons_mem hy (fun _ => hx))).symm

theorem possible_iff (h : TransitiveZF N) (hm : N.Countable) (hk : K ∈ N)
    {G : Set (P K)} (hg : (site h hk).GroundGeneric G) (φ : Formula 2)
    (hx : x ∈ N) (hy : y ∈ N) :
    possible N K φ x y ↔ φ.sat ((site h hk).ext G) (args x y) :=
  (possible_test h hk φ x y).trans
    ((site h hk).weak_decides h hm (site_homogeneous h hk) hg φ
      (a := args x y) (Definable.cons_mem hy (fun _ => hx))).symm

theorem possible_iff_all (h : TransitiveZF N) (hm : N.Countable) (hk : K ∈ N)
    (φ : Formula 2) (hx : x ∈ N) (hy : y ∈ N) :
    possible N K φ x y ↔ ∀ G, (site h hk).GroundGeneric G →
      φ.sat ((site h hk).ext G) (args x y) := by
  constructor
  · exact fun e _ hg => (possible_iff h hm hk hg φ hx hy).mp e
  · intro e
    obtain ⟨G,hg,_⟩ := (site h hk).generic_exists h hm ((decode K).symm (start K))
    exact (possible_iff h hm hk hg φ hx hy).mpr (e G hg)

end Idempotent_Ultrafilters.Universe.Collapse
