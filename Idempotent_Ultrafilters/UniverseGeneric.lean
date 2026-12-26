module

public import Idempotent_Ultrafilters.UniverseInfinite

/-! # Reservoir forcing over the real domain of a transitive universe -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

structure Reservoir (M : Set V) where
  val : Set ℕ
  mem : val ∈ reals M
  inf : val.Infinite

variable {M : Set V}

instance : Preorder (Reservoir M) where
  le p q := (p.val \ q.val).Finite
  le_refl p := by simp
  le_trans p q r e f := by
    apply (e.union f).subset
    rintro n ⟨hn,hn'⟩
    by_cases h : n ∈ q.val
    · exact Or.inr ⟨h,hn'⟩
    · exact Or.inl ⟨hn,h⟩

theorem Reservoir.finite {p q : Reservoir M} (e : p ≤ q) : (p.val \ q.val).Finite := e

theorem Reservoir.of_subset {p q : Reservoir M} (e : p.val ⊆ q.val) : p ≤ q :=
  show (p.val \ q.val).Finite from (sdiff_eq_empty.mpr e).symm ▸ finite_empty

def reservoirTests (M : Set V) : Set (Set (Reservoir M)) :=
  {D | Dense D ∧ ∃ t ∈ M, D = {p | real p.val ∈ t}}

def Generic (G : Set (Reservoir M)) := IsFilter G ∧ Meets G (reservoirTests M)

def genericFamily (G : Set (Reservoir M)) := Reservoir.val '' G

theorem tests_countable (hc : M.Countable) : (reservoirTests M).Countable := by
  apply (hc.image (fun t : V => {p : Reservoir M | real p.val ∈ t})).mono
  rintro _ ⟨_,t,ht,e⟩
  exact ⟨t,ht,e.symm⟩

theorem exists_generic (hc : M.Countable) (p : Reservoir M) :
    ∃ G, Generic G ∧ p ∈ G := by
  obtain ⟨G,hg,hp,hm⟩ := exists_filter p (tests_countable hc) (fun _ h => h.1)
  exact ⟨G,⟨hg,hm⟩,hp⟩

variable {G : Set (Reservoir M)}

theorem Generic.hit (hg : Generic G) (h : TransitiveZF M) (P : Set ℕ → Prop)
    (hp : Definable M (fun v : Env 1 => P (asReal (v 0))))
    (hd : ∀ p : Reservoir M, ∃ q ≤ p, P q.val) : ∃ p ∈ G, P p.val := by
  have e : {p : Reservoir M | P p.val} ∈ reservoirTests M := by
    refine ⟨fun p => ?_,_,byRule h P hp,?_⟩
    · obtain ⟨q,hq,hp'⟩ := hd p
      exact ⟨q,hp',hq⟩
    · ext p
      simp [p.mem]
  exact hg.2 _ e

theorem Generic.contains (hg : Generic G) {p : Reservoir M} (hp : p ∈ G) {A : Set ℕ}
    (ha : A ∈ reals M) (e : (p.val \ A).Finite) : A ∈ genericFamily G := by
  have hi : A.Infinite := by
    apply (p.inf.sdiff e).mono
    exact fun _ hn => by_contra fun h => hn.2 ⟨hn.1,h⟩
  exact ⟨⟨A,ha,hi⟩,hg.1.upward hp e,rfl⟩

theorem Generic.base (hg : Generic G) (h : TransitiveZF M) :
    FreeBase (reals M) (genericFamily G) := by
  obtain ⟨p,hp⟩ := hg.1.inhabited
  have hh := tailFamily_base h
  refine ⟨?_,hg.contains hp (hh.subset hh.univ) (by simp),?_,?_,?_,?_⟩
  · rintro _ ⟨q,_,rfl⟩
    exact q.mem
  · rintro ⟨q,_,he⟩
    exact q.inf (he.symm ▸ finite_empty)
  · rintro _ _ ⟨q,hq,rfl⟩ hy s
    exact hg.contains hq hy (by rw [sdiff_eq_empty.mpr s]; exact finite_empty)
  · rintro _ _ ⟨q,hq,rfl⟩ ⟨r,hr,rfl⟩
    obtain ⟨s,hs,e,f⟩ := hg.1.common hq hr
    apply hg.contains hs (inter_mem_reals h q.mem r.mem)
    rw [sdiff_inter]
    exact (Reservoir.finite e).union (Reservoir.finite f)
  · intro n
    exact hg.contains hp (tail_mem_reals h n) ((finite_Iio n).subset fun _ e =>
      Nat.lt_of_not_ge e.2)

end Idempotent_Ultrafilters.Universe
