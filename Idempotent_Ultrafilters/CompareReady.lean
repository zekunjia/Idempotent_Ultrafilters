module

public import Idempotent_Ultrafilters.CompareName
public import Idempotent_Ultrafilters.CompareProduct
public import Idempotent_Ultrafilters.ComparePairs
public import Idempotent_Ultrafilters.CollapseLabels

/-! # Viable readings over a common earlier model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

def Pseudo (w : Mixed.Family) (X : Set ℕ) :=
  X.Infinite ∧ ∀ A ∈ w, (X \ A).Finite

theorem Pseudo.contains {w : Mixed.Family} {X : Set ℕ} (hx : Pseudo w X)
    (hw : Mixed.FreeOn (reals M) w) (Y : Set ℕ) (hy : Y ∈ reals M) (e : X ⊆ Y) :
    Y ∈ w := by
  refine (hw.either Y hy).resolve_right fun h => hx.1 ?_
  exact (hx.2 _ h).subset fun _ a => ⟨a,fun b => b (e a)⟩

theorem Pseudo.inter {w : Mixed.Family} {X A B : Set ℕ} (hx : Pseudo w X)
    (ha : A ∈ w) (hb : B ∈ w) : (A ∩ B).Infinite := by
  apply (hx.1.sdiff ((hx.2 A ha).union (hx.2 B hb))).mono
  intro i hi
  exact ⟨of_not_not fun e => hi.2 (Or.inl ⟨hi.1,e⟩),
    of_not_not fun e => hi.2 (Or.inr ⟨hi.1,e⟩)⟩

namespace Collapse

variable {D : Set V} {K a b d : V} {G : Set (P K)}

theorem Intermediate.ready {e : InaccessibleCut M D K} {h : TransitiveZF M}
    (m : Intermediate e h G N)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    {I : Type} [Preorder I]
    (T : Site N I)
    {A : V} (hA : A ∈ D) (sub : T.carrier ⊆ A) {H : Set I}
    (hh : T.GroundGeneric H) (hy : T.labels H ∈ (site h e.height).ext G)
    {w : Mixed.Family} (hw : family w ∈ N)
    (hf : Mixed.FreeOn (reals N) w)
    {x : V} (hx : x ∈ N)
    (φ : Formula 2) {X : Set ℕ} (hX : X ∈ reals (T.ext H)) (ps : Pseudo w X)
    (ht : φ.sat ((site h e.height).ext G) (args x (real X))) :
    let W := (site h e.height).ext G
    ∃ u ∈ N, ∃ p : I,
      (∀ r ≤ p, T.support u r ∈ w) ∧
      ∀ F, T.GroundGeneric F → T.labels F ∈ W → p ∈ F →
        ∃ Y ∈ reals W, T.value F u = real Y ∧ φ.sat W (args x (real Y)) := by
  intro W
  have hn := m.zf
  have hk := m.base e.height
  have ww := (site h e.height).generic_extension h hg
  have sb := m.sub hg
  have model := m
  obtain ⟨ψ,spec⟩ := possible_formula φ
  have char (F) (g : T.GroundGeneric F) (m : T.labels F ∈ W) (Y : Set ℕ)
      (y : Y ∈ reals (T.ext F)) :
      ψ.sat (T.ext F) (Fin.cons (real Y) (args K x)) ↔ φ.sat W (args x (real Y)) := by
    have fx := T.includes hn g.1 hx
    exact (spec _ (T.generic_extension hn g) _ (T.includes hn g.1 hk) _ fx _ y).trans
      ((model.extend hc hg T hA sub g m).transfer hm hc hg φ fx y)
  obtain ⟨u,hu,eu,p,hp,force⟩ :=
    T.persistent_real hn hh ψ hk hx hX ((char H hh hy X hX).mpr ht)
  obtain ⟨q,qp,_,pos⟩ := T.support_below hn hw hu hh eu (ps.contains hf) p hp
  refine ⟨u,hu,q,pos,?_⟩
  intro F g m hq
  obtain ⟨Y,y,eq,sat⟩ := force F g (g.1.upward hq qp)
  exact ⟨Y,T.minimal hn ww sb m y,eq,(char F g m Y y).mp sat⟩

theorem ready (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hm : M.Countable) (hc : InternalChoice M) (hg : (site h e.height).GroundGeneric G)
    (ha : a ∈ K) {I : Type} [Preorder I]
    (T : Site ((site h (h.transitive e.height ha)).ext (trace a G)) I)
    {A : V} (hA : A ∈ D) (sub : T.carrier ⊆ A) {H : Set I}
    (hh : T.GroundGeneric H) (hy : T.labels H ∈ (site h e.height).ext G)
    {w : Mixed.Family} (hw : family w ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (hf : Mixed.FreeOn (reals ((site h (h.transitive e.height ha)).ext (trace a G))) w)
    {x : V} (hx : x ∈ (site h (h.transitive e.height ha)).ext (trace a G))
    (φ : Formula 2) {X : Set ℕ} (hX : X ∈ reals (T.ext H)) (ps : Pseudo w X)
    (ht : φ.sat ((site h e.height).ext G) (args x (real X))) :
    let W := (site h e.height).ext G
    ∃ u ∈ (site h (h.transitive e.height ha)).ext (trace a G), ∃ p : I,
      (∀ r ≤ p, T.support u r ∈ w) ∧
      ∀ F, T.GroundGeneric F → T.labels F ∈ W → p ∈ F →
        ∃ Y ∈ reals W, T.value F u = real Y ∧ φ.sat W (args x (real Y)) :=
  (stage_intermediate e h hg ha).ready hm hc hg T hA sub hh hy hw hf hx φ hX ps ht

end Collapse

end Idempotent_Ultrafilters.Universe
