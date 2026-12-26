module

public import Idempotent_Ultrafilters.LevelSmall

/-!
# Countable elementary supports

One enlargement of the index set supplies witnesses for all requests
using the old support. Taking the union after countably many enlargements
suffices since every request depends on finitely many indices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe (V)

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

structure Enlarge (C D : Set I) : Prop where
  sub : C ⊆ D
  separates : ∀ x ∈ small C, ∀ y ∈ small C, x ≠ y → ∃ z ∈ small D, ¬(z ∈ x ↔ z ∈ y)
  reflects : ∀ i ∈ C, ∀ x ∈ small C, x ∈ earlier i →
    ∃ t : Name I, t.Valid ∧ t.support ⊆ D ∧ t.level < i ∧ value t = x
  witnesses : ∀ i ∈ C, ∀ (φ : Form) (l : List V), (∀ x ∈ l, x ∈ small C) →
    (∃ y ∈ earlier i, φ.Holds (earlier i) Eq (· ∈ ·) (y::l)) →
      ∃ y ∈ small D, y ∈ earlier i ∧ φ.Holds (earlier i) Eq (· ∈ ·) (y::l)

theorem enlarge {C : Set I} (hc : C.Countable) : ∃ D : Set I, D.Countable ∧ Enlarge C D := by
  let _ : Countable C := hc.to_subtype
  let _ : Countable (small C) := (small_countable hc).to_subtype
  obtain ⟨E,hE,e⟩ := cover_supports (fun a : small C × small C => fun t : Name I =>
    t.Valid ∧ ¬(value t ∈ a.1.val ↔ value t ∈ a.2.val))
  obtain ⟨F,hF,f⟩ := cover_supports (fun a : C × small C => fun t : Name I =>
    t.Valid ∧ t.level < a.1.val ∧ value t = a.2.val)
  obtain ⟨G,hG,g⟩ := cover_supports (fun a : C × Form × List (small C) => fun t : Name I =>
    t.Valid ∧ t.level < a.1.val ∧
      a.2.1.Holds (earlier a.1.val) Eq (· ∈ ·) (value t :: a.2.2.map Subtype.val))
  let D := C ∪ (E ∪ (F ∪ G))
  have eD : E ⊆ D := fun _ h => Or.inr (Or.inl h)
  have fD : F ⊆ D := fun _ h => Or.inr (Or.inr (Or.inl h))
  have gD : G ⊆ D := fun _ h => Or.inr (Or.inr (Or.inr h))
  refine ⟨D,hc.union (hE.union (hF.union hG)),Set.subset_union_left,?_,?_,?_⟩
  · intro x hx y hy ne
    have ex : ∃ z, ¬(z ∈ x ↔ z ∈ y) := by
      by_contra! hn
      exact ne (ZFSet.ext hn)
    obtain ⟨z,hz⟩ := ex
    have zd : z ∈ domain I := by
      by_cases z1 : z ∈ x
      · exact domain_trans x (small_domain C hx) z z1
      · have z2 : z ∈ y := by
          by_contra hz'
          exact hz (iff_of_false z1 hz')
        exact domain_trans y (small_domain C hy) z z2
    obtain ⟨t,ht,rfl⟩ := zd
    obtain ⟨u,hu,vu,eu⟩ := e (⟨x,hx⟩,⟨y,hy⟩) ⟨t,ht,hz⟩
    exact ⟨_,small_iff.mpr ⟨u,vu,hu.trans eD,rfl⟩,eu⟩
  · intro i hi x hx xe
    obtain ⟨u,hu,vu,lu,eu⟩ := f (⟨i,hi⟩,⟨x,hx⟩) xe
    exact ⟨u,vu,hu.trans fD,lu,eu⟩
  · intro i hi φ l hl
    obtain ⟨m,rfl⟩ := list_preimage l hl
    rintro ⟨z,⟨t,ht,lt,rfl⟩,e'⟩
    obtain ⟨u,hu,vu,lu,eu⟩ := g (⟨i,hi⟩,φ,m) ⟨t,ht,lt,e'⟩
    exact ⟨_,small_iff.mpr ⟨u,vu,hu.trans gD,rfl⟩,⟨u,vu,lu,rfl⟩,eu⟩

theorem closed_union {s : ℕ → Set I} (hs : ∀ n, Enlarge (s n) (s (n+1))) :
    Closed (⋃ i, s i) := by
  have mono : Monotone s := monotone_nat_of_le_succ fun i => (hs i).sub
  have into (n : ℕ) := Set.subset_iUnion s n
  constructor
  · intro x hx y hy ne
    obtain ⟨m,hm⟩ := stage_of_small mono hx
    obtain ⟨n,hn⟩ := stage_of_small mono hy
    obtain ⟨z,hz,e⟩ := (hs (max m n)).separates x
      (small_mono (mono (le_max_left _ _)) hm) y (small_mono (mono (le_max_right _ _)) hn) ne
    exact ⟨z,small_mono (into _) hz,e⟩
  · intro i x hx he
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp i.property
    obtain ⟨n,hn⟩ := stage_of_small mono hx
    obtain ⟨u,vu,su,lu,eu⟩ := (hs (max m n)).reflects i.val (mono (le_max_left _ _) hm)
      x (small_mono (mono (le_max_right _ _)) hn) he
    obtain ⟨t,rfl⟩ := Name.range_subtype.mpr (su.trans (into _))
    rw [Name.map_level] at lu
    exact ⟨t,(Name.valid_subtype t).mp vu,lu,eu⟩
  · intro i φ l hl he
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp i.property
    obtain ⟨n,hn⟩ := stage_of_list (small_mono.comp mono) l
      (fun x hx => stage_of_small mono (hl x hx))
    obtain ⟨y,hy,r⟩ := (hs (max m n)).witnesses i.val (mono (le_max_left _ _) hm)
      φ l (fun x hx => small_mono (mono (le_max_right _ _)) (hn x hx)) he
    exact ⟨y,small_mono (into _) hy,r⟩

theorem exists_closed (I : Type) [LinearOrder I] [WellFoundedLT I] {A : Set V}
    (ha : A.Countable) (sub : A ⊆ domain I) :
    ∃ C : Set I, C.Countable ∧ A ⊆ small C ∧ Closed C := by
  obtain ⟨C,hc,cs⟩ := small_cover I ha sub
  let T := {D : Set I // D.Countable}
  let step (c : T) : T := ⟨(enlarge c.property).choose,(enlarge c.property).choose_spec.1⟩
  let s : ℕ → T := Nat.rec ⟨C,hc⟩ (fun _ t => step t)
  let t (i : ℕ) := (s i).val
  have he (i) : Enlarge (t i) (t (i+1)) := (enlarge (s i).property).choose_spec.2
  exact ⟨⋃ i, t i,Set.countable_iUnion (fun i => (s i).property),
    cs.trans (small_mono (Set.subset_iUnion t 0)),closed_union he⟩

end Idempotent_Ultrafilters.Constructible
