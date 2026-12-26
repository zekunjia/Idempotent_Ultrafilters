module

public import Idempotent_Ultrafilters.FragmentBase

/-! # Absolute terms and their graphs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

variable {n m : ℕ}

structure Expr (f : Env n → V) : Prop where
  closed : ∀ᶠ M in fragments, ∀ v, (∀ i, v i ∈ M) → f v ∈ M
  graph : Test fun _ (v : Env (n+1)) => v 0 = f (drop v)

namespace Expr

variable {f g r : Env n → V}

theorem var (i : Fin n) : Expr fun v => v i :=
  ⟨Eventually.of_forall fun _ _ hv => hv i,.eq 0 i.succ,Eventually.of_forall fun _ _ _ => Iff.rfl⟩

theorem of_graph (t : Test fun _ (v : Env (n+1)) => v 0 = f (drop v))
    (e : ∀ M, TransitiveZF M → ∀ v, (∀ i, v i ∈ M) → f v ∈ M) : Expr f := by
  have b := exValue (fun _ v z => z = f v) t
  exact ⟨(b.transfer (fun M h v hv => ⟨_,e M h v hv,rfl⟩)).mono
    fun M a v hv => by simpa using a v hv,t⟩

theorem reindex (a : Expr f) (u : Fin n → Fin m) : Expr fun v => f (v ∘ u) := by
  refine ⟨a.closed.mono (fun _ h v hv => h _ (fun _ => hv _)),?_⟩
  apply (a.graph.reindex (liftIndex u)).congr
  intro _ v _
  have he : drop (v ∘ liftIndex u) = drop v ∘ u := by funext i; simp [liftIndex,drop]
  rw [he]
  simp [liftIndex]

theorem weaken (a : Expr f) : Expr fun v : Env (n+1) => f (drop v) := a.reindex Fin.succ

theorem bind (a : Expr f) (P : Set V → Env n → V → Prop)
    (t : Test fun M (v : Env (n+1)) => P M (drop v) (v 0)) :
    Test fun M v => P M v (f v) := by
  apply (exValue (fun M v z => z = f v ∧ P M v z) (a.graph.and t)).congr'
  filter_upwards [a.closed] with M e v hv
  simp [e v hv]

theorem eq (a : Expr f) (b : Expr g) : Test fun _ v => f v = g v :=
  a.bind (fun _ v z => z = g v) b.graph

theorem mem (a : Expr f) (b : Expr g) : Test fun _ v => f v ∈ g v := by
  apply a.bind (fun _ v z => z ∈ g v)
  apply b.weaken.bind (fun _ v z => v 0 ∈ z)
  exact ⟨.mem 1 0,Eventually.of_forall fun _ _ _ => Iff.rfl⟩

theorem of_membership
    (e : ∀ M, TransitiveZF M → ∀ v, (∀ i, v i ∈ M) → f v ∈ M)
    (t : Test fun _ (v : Env (n+1)) => v 0 ∈ f (drop v))
    (sub : ∀ᶠ M in fragments, ∀ v, (∀ i, v i ∈ M) → ∀ x ∈ f v, x ∈ M) : Expr f := by
  refine of_graph ?_ e
  have a : Test fun _ (v : Env (n+2)) => v 0 ∈ f (drop (drop v)) := by
    apply (t.reindex (liftIndex Fin.succ)).congr
    intro _ v _
    have he : drop (v ∘ liftIndex Fin.succ) = drop (drop v) := by
      funext i; simp [liftIndex,drop]
    rw [he]
    simp [liftIndex]
  apply (allValue (fun _ (v : Env (n+1)) z => z ∈ v 0 ↔ z ∈ f (drop v))
    (((var 0).mem (var 1)).iff a)).congr'
  filter_upwards [down,sub] with M d s v hv
  exact ⟨fun h => ZFSet.ext fun x => ⟨fun hx => (h x (d (hv 0) hx)).mp hx,
    fun hx => (h x (s _ (fun i => hv i.succ) x hx)).mpr hx⟩,fun h x _ => by rw [h]⟩

end Expr

theorem top (n : ℕ) : Expr fun v : Env (n+1) => v 0 := Expr.var 0

end Idempotent_Ultrafilters.Universe.Fragment
