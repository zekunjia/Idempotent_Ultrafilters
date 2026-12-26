module

public import Idempotent_Ultrafilters.UniverseChoicePicks
public import Idempotent_Ultrafilters.UniverseTrace

/-!
# Maximal elements of internal preorders

The upper-bound hypothesis is tested only on chains belonging to the
transitive model. Neither antisymmetry nor a quotient of the preorder
is needed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

theorem rel_max {M : Set V} (h : TransitiveZF M) (hc : InternalChoice M) {A : V}
    (ma : A ∈ M) (ne : ∃ a, a ∈ A) {R : V → V → Prop}
    (d : ∀ {k : ℕ} {x y : Env k → V}, Term M x → Term M y →
      Definable M fun v => R (x v) (y v))
    (refl : ∀ a ∈ A, R a a)
    (trans : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, R a b → R b c → R a c)
    (bound : ∀ C ∈ M, C ⊆ A → (∃ c, c ∈ C) →
      (∀ x ∈ C, ∀ y ∈ C, R x y ∨ R y x) → ∃ a ∈ A, ∀ x ∈ C, R x a) :
    ∃ a ∈ A, ∀ b ∈ A, R a b → R b a := by
  let Chain (C : V) := ∀ x ∈ C, ∀ y ∈ C, R x y ∨ R y x
  have test : Definable M fun v : Env 1 => Chain (v 0) := by
    unfold Chain
    apply Tower.ball h (first M 0)
    apply Tower.ball h (first M 0).weaken
    have x := (first M 1).weaken
    have y := first M 2
    exact (d x y).or (d y x)
  obtain ⟨P,mp,ep⟩ := h.power _ ma
  obtain ⟨B,mb,eb⟩ := test.separate h mp
  have mem (C) : C ∈ B ↔ (C ∈ M ∧ C ⊆ A) ∧ Chain C := by rw [eb,ep]
  have empty : ∅ ∈ B := (mem _).mpr ⟨⟨h.empty,ZFSet.empty_subset _⟩,
    fun _ e => (ZFSet.notMem_empty _ e).elim⟩
  have closed (D) (md : D ∈ M) (sd : D ⊆ B) (_ : ∃ c, c ∈ D) (ord : Tower.Chain D) :
      ZFSet.sUnion D ∈ B := by
    have ok := fun c (e : c ∈ D) => (mem c).mp (sd e)
    refine (mem _).mpr ⟨⟨h.unions _ md,?_⟩,?_⟩
    · intro x hx
      obtain ⟨c,ec,hx⟩ := ZFSet.mem_sUnion.mp hx
      exact (ok _ ec).1.2 hx
    · intro x hx y hy
      obtain ⟨c,ec,hx⟩ := ZFSet.mem_sUnion.mp hx
      obtain ⟨f,ef,hy⟩ := ZFSet.mem_sUnion.mp hy
      rcases ord _ ec _ ef with sub|sub
      · exact (ok _ ef).2 x (sub hx) y hy
      · exact (ok _ ec).2 x hx y (sub hy)
  obtain ⟨C,ec,maximal⟩ := inclusion_max h (hc.picks h) mb ⟨_,empty⟩ closed
  obtain ⟨⟨mc,sc⟩,chain⟩ := (mem C).mp ec
  have admit (b) (hb : b ∈ A) (up : ∀ x ∈ C, R x b) : b ∈ C := by
    have larger : insert b C ∈ B := by
      refine (mem _).mpr ⟨⟨insert_mem h (h.transitive ma hb) mc,?_⟩,?_⟩
      · intro x hx
        rcases ZFSet.mem_insert_iff.mp hx with rfl|hx
        · exact hb
        · exact sc hx
      · intro x hx y hy
        rcases ZFSet.mem_insert_iff.mp hx with rfl|cx <;>
          rcases ZFSet.mem_insert_iff.mp hy with rfl|cy
        · exact Or.inl (refl _ hb)
        · exact Or.inr (up _ cy)
        · exact Or.inl (up _ cx)
        · exact chain _ cx _ cy
    exact maximal _ larger (fun _ e => ZFSet.mem_insert_of_mem _ e) (ZFSet.mem_insert _ _)
  have nonempty : ∃ c, c ∈ C := by
    rcases ZFSet.eq_empty_or_nonempty C with e|e
    · obtain ⟨b,hb⟩ := ne
      exact ⟨b,admit b hb fun _ z => (ZFSet.notMem_empty _ (e ▸ z)).elim⟩
    · exact e
  obtain ⟨a,ha,up⟩ := bound C mc sc nonempty chain
  refine ⟨a,ha,fun b hb ab => up b (admit b hb ?_)⟩
  exact fun x hx => trans x (sc hx) a ha b hb (up x hx) ab

end Idempotent_Ultrafilters.Universe
