module

public import Idempotent_Ultrafilters.FragmentPoint
public import Idempotent_Ultrafilters.FragmentStep
public import Idempotent_Ultrafilters.FragmentCompare
public import Idempotent_Ultrafilters.FragmentPresentation
public import Idempotent_Ultrafilters.RelativeLReals

/-! # Absolute keys for the constructible sets -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

open RelativeL

variable {k : ℕ} {a b p q x y : V}

/-- The ordinal is compared first. At a fixed ordinal we use a single
tree packing the formula and the finite ordinal parameters. -/
def Key (a p x : V) := a.IsOrdinal ∧ Point (level ∅ a) p x

theorem key {a p x : Env k → V} (ha : Expr a) (hp : Expr p) (hx : Expr x) :
    Test fun _ v => Key (a v) (p v) (x v) :=
  ha.ordinal.and (point ha.level hp hx)

theorem valid (a p x) (e : Key a p x) : a.IsOrdinal ∧ PureSeed p :=
  ⟨e.1,e.2.pure⟩

theorem unique (a p x y) (e : Key a p x) (d : Key a p y) : x = y :=
  e.2.unique d.2

structure Closed (M : Set V) : Prop where
  cert : Complete M
  level_mem : ∀ a ∈ M, level ∅ a ∈ M
  pairs : ∀ a ∈ M, ∀ b ∈ M, ZFSet.pair a b ∈ M

theorem closed : ∀ᶠ M in fragments, Closed M := by
  have l := (top 0).level.closed
  have p := ((Expr.var (0 : Fin 2)).pair (Expr.var 1)).closed
  filter_upwards [complete,l,p] with M c lm pm
  exact ⟨c,fun a ha => lm ![a] (Definable.cons_mem ha (fun i => Fin.elim0 i)),
    fun a ha b hb => pm ![a,b] (Definable.cons_mem ha
      (Definable.cons_mem hb (fun i => Fin.elim0 i)))⟩

theorem Closed.includes (d : Closed N) (ma : a ∈ N) (e : Key a p x) : p ∈ N ∧ x ∈ N :=
  ⟨e.2.mem d.cert (d.level_mem a ma) d.pairs,d.cert.1 (d.level_mem a ma) e.2.1⟩

theorem Closed.earlier (d : Closed N) (mb : b ∈ N) (l : Before a p b q) (e : Key a p x) :
    a ∈ N ∧ p ∈ N ∧ x ∈ N := by
  have ma : a ∈ N := l.elim (fun i => d.cert.1 mb i) (fun u => u.1.symm ▸ mb)
  exact ⟨ma,d.includes ma e⟩

theorem constructible_fixed (h : TransitiveZF M) : build (build M ∅) ∅ = build M ∅ := by
  have tr : (∅ : V).IsTransitive := by intro _ e; simp at e
  have z := build_zf h h.empty tr
  refine Set.Subset.antisymm (build_sub z z.empty) ?_
  exact fun _ ⟨a,ma,oa,hx⟩ => ⟨a,ordinals h tr ma oa,oa,hx⟩

/-- No assumption about nonconstructible sets in the surrounding
universe, or about the height of its ordinals, is needed. -/
theorem key_exists (h : TransitiveZF M) (hx : x ∈ build M ∅) :
    ∃ a ∈ M, ∃ p ∈ M, Key a p x := by
  have tr : (∅ : V).IsTransitive := by intro _ e; simp at e
  have z := build_zf h h.empty tr
  have sub := build_sub h h.empty
  have eq := constructible_fixed h
  obtain ⟨a,ma,oa,hxl,p,mp,hp,φ,he⟩ := presentation z eq (top 0).level hx
  have mk : Key a (ZFSet.pair (Bounded.code φ) p) x :=
    ⟨oa,hxl,p,mp,hp,φ,rfl,he⟩
  exact ⟨a,sub ma,_,((at_zf closed h).includes (sub ma) mk).1,mk⟩

end Idempotent_Ultrafilters.Universe.Fragment
