module

public import Idempotent_Ultrafilters.FragmentAbsolute
public import Idempotent_Ultrafilters.RealOrdinalHull
public import Idempotent_Ultrafilters.UniverseOrderAbsolute

/-! # A set-like class order for finite trees of ordinal parameters

Place earlier cumulative layers first, breaking ties by the absolute tree order.
Every initial segment is bounded by each layer containing its endpoint.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Hierarchy SeedOrder

variable {M S : Set V} {k n : ℕ}

/-- Instantiate an absolute finite-fragment formula with named terms. -/
theorem Fragment.Test.instantiate {P : Set V → Env n → Prop} (t : Fragment.Test P)
    (h : TransitiveZF M) {e : Env k → Env n}
    (he : ∀ i, Universe.Expr M S (fun v => e v i)) :
    Named M S (fun v => P M (e v)) := by
  obtain ⟨φ,f⟩ := t
  have dom {l : ℕ} {z : Env l → V} (a : Universe.Expr M S z) : Named M S fun v => z v ∈ M :=
    (a.eq a).congr fun v hv => iff_of_true rfl (a.closed v hv)
  exact (Named.instantiate (Set.Subset.refl M) dom φ he).congr fun v hv =>
    (Fragment.at_zf f h _ fun i => (he i).closed _ hv).symm

namespace OrdinalSeed

variable {x y z : V} {a b : Env k → V}

def NoLater (M : Set V) (x y : V) : Prop :=
  ∀ W ∈ M, Layer M W → y ∈ W → x ∈ W

def Before (M : Set V) (x y : V) : Prop :=
  PureSeed x ∧ PureSeed y ∧ NoLater M x y ∧ (NoLater M y x → Absolute x y)

theorem pure_named (h : TransitiveZF M) (a' : Expr M S a) :
    Named M S fun v => PureSeed (a v) :=
  Fragment.Test.instantiate (Fragment.top 0).pure h (e := fun v _ => a v) (fun _ => a')

theorem absolute_named (h : TransitiveZF M) (a' : Expr M S a) (b' : Expr M S b) :
    Named M S fun v => Absolute (a v) (b v) := by
  apply Fragment.Test.instantiate ((Fragment.top 1).absolute (Fragment.top 0).weaken) h
    (e := fun v => Fin.cons (a v) (fun _ => b v))
  intro i
  cases i using Fin.cases with
  | zero => exact a'
  | succ _ => simpa only [Fin.cons_succ] using b'

theorem noLater_named (a' : Expr M S a) (b' : Expr M S b) :
    Named M S fun v => NoLater M (a v) (b v) := by
  unfold NoLater
  apply Named.allValue
  have w := top M S k
  exact (layer_test w).imp ((b'.weaken.mem w).imp (a'.weaken.mem w))

theorem before_named (h : TransitiveZF M) (a' : Expr M S a) (b' : Expr M S b) :
    Named M S fun v => Before M (a v) (b v) :=
  (pure_named h a').and ((pure_named h b').and ((noLater_named a' b').and
    ((noLater_named b' a').imp (absolute_named h a' b'))))

theorem NoLater.trans (f : NoLater M x y) (g : NoLater M y z) : NoLater M x z :=
  fun _ m w e => f _ m w (g _ m w e)

theorem Before.trans (f : Before M x y) (g : Before M y z) : Before M x z :=
  ⟨f.1,g.2.1,f.2.2.1.trans g.2.2.1,fun e =>
    (f.2.2.2 (g.2.2.1.trans e)).trans (g.2.2.2 (e.trans f.2.2.1))⟩

theorem Before.antisymm (f : Before M x y) (g : Before M y x) : x = y :=
  (f.2.2.2 g.2.2.1).antisymm (g.2.2.2 f.2.2.1)

theorem least (h : TransitiveZF M) (A : Set V)
    (ok : ∀ x ∈ A, x ∈ M ∧ PureSeed x) (ne : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, Before M x y := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨W,hw,xw⟩ := bounded h (ok _ hx).1
  let P := {L : V | Layer M L ∧ ∃ x ∈ A, x ∈ L}
  obtain ⟨L,⟨hl,b⟩,m⟩ := ZFSet.mem_wf.has_min P ⟨W,hw,x,hx,xw⟩
  obtain ⟨u,⟨hu,d⟩,l⟩ := Absolute.least {x | x ∈ A ∧ x ∈ L} (fun _ e => (ok _ e.1).2) b
  refine ⟨u,hu,fun v hv => ⟨(ok _ hu).2,(ok _ hv).2,?_,fun e => l v ⟨hv,e _ (hl.mem h) hl d⟩⟩⟩
  intro Y _ hy ey
  rcases hl.compare hy h with f|rfl|f
  · exact hy.transitive h f d
  · exact d
  · exact (m Y ⟨hy,v,hv,ey⟩ f).elim

theorem total (h : TransitiveZF M) (mx : x ∈ M) (my : y ∈ M)
    (px : PureSeed x) (py : PureSeed y) : Before M x y ∨ Before M y x := by
  obtain ⟨a,ha,t⟩ := least h {x,y} (by simp [mx,my,px,py]) ⟨x,by simp⟩
  rcases Set.mem_insert_iff.mp ha with rfl|e
  · exact Or.inl (t _ (by simp))
  · obtain rfl := Set.mem_singleton_iff.mp e
    exact Or.inr (t _ (by simp))

theorem restrict (h : TransitiveZF M) {X : V} (f : Layer M X) :
    ∃ W ∈ M, ∃ L ∈ M, IndexOrder M W L ∧ (∀ u, u ∈ W ↔ u ∈ X ∧ PureSeed u) ∧
      ∀ u ∈ W, ∀ v ∈ W, ZFSet.pair u v ∈ L ↔ Before M u v := by
  obtain ⟨W,mw,w⟩ := (pure_named h (top M ∅ 0)).forget.separate h (f.mem h)
  obtain ⟨L,ml,l⟩ := relation_set h mw mw (R := Before M)
    (before_named h (top M ∅ 1) (top M ∅ 0).weaken).forget
  have test (u) (hu : u ∈ W) (v) (hv : v ∈ W) : ZFSet.pair u v ∈ L ↔ Before M u v := by
    rw [l]
    refine ⟨?_,fun e => ⟨u,hu,v,hv,e,rfl⟩⟩
    rintro ⟨_,_,_,_,e,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact e
  refine ⟨W,mw,L,ml,⟨?_,?_,?_⟩,w,test⟩
  · intro a ha b hb e d
    exact ((test _ ha _ hb).mp e).antisymm ((test _ hb _ ha).mp d)
  · intro a ha b hb c hc e d
    exact (test _ ha _ hc).mpr (((test _ ha _ hb).mp e).trans ((test _ hb _ hc).mp d))
  · intro B _ sub ne
    obtain ⟨u,hu,p⟩ := least h {z | z ∈ B}
      (fun z hz => ⟨h.transitive mw (sub hz),((w z).mp (sub hz)).2⟩) ne
    exact ⟨u,hu,fun v hv => (test u (sub hu) v (sub hv)).mpr (p _ hv)⟩

end OrdinalSeed
end Idempotent_Ultrafilters.Universe
