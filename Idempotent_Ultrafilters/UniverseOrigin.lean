module

public import Idempotent_Ultrafilters.UniverseHull

/-! # Classifying free ultrafilters after adjoining one family and closing under pairs and unions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName ForcingName.Formula Function

variable {M : Set V} {G : Set (Reservoir M)} {x y g : V}

def Origin (M : Set V) (g x : V) :=
  ∀ k : ℕ, (∀ z ∈ ZFSet.sUnion^[k] x, z ∈ M) →
    ZFSet.sUnion^[k] x ∈ M ∨ g ⊆ ZFSet.sUnion^[k] x

theorem origin_old (h : TransitiveZF M) (hx : x ∈ M) : Origin M g x := by
  intro k hsub
  clear hsub
  left
  induction k with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact h.unions _ ih

theorem Origin.pair (hx : Origin M g x) (hy : Origin M g y) (h : TransitiveZF M) :
    Origin M g ({x,y} : V) := by
  intro k
  cases k with
  | zero =>
    intro e
    exact Or.inl (h.pairing _ (e _ (ZFSet.mem_pair.mpr (Or.inl rfl))) _
      (e _ (ZFSet.mem_pair.mpr (Or.inr rfl))))
  | succ k =>
    rw [iterate_succ_apply,ZFSet.sUnion_pair,iter_union]
    intro e
    rcases hx k (fun z hz => e z (ZFSet.mem_union.mpr (Or.inl hz))) with a | a
    · rcases hy k (fun z hz => e z (ZFSet.mem_union.mpr (Or.inr hz))) with b | b
      · exact Or.inl (h.unions _ (h.pairing _ a _ b))
      · exact Or.inr (fun _ hz => ZFSet.mem_union.mpr (Or.inr (b hz)))
    · exact Or.inr (fun _ hz => ZFSet.mem_union.mpr (Or.inl (a hz)))

theorem hull_origin (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hg : Generic G) : ∀ x ∈ model (hull (seed M)) G, Origin M (family (genericFamily G)) x := by
  rintro _ ⟨x,hx,rfl⟩
  refine hull_induct (Q := fun y => Origin M (family (genericFamily G)) (y.val G))
    ?_ ?_ ?_ x hx
  · intro y hy
    have hy' : y.val G ∈ model (seed M) G := ⟨y,hy,rfl⟩
    rw [seed_value h hm hc hg] at hy'
    rcases hy' with he | he
    · rw [he]
      intro k
      cases k with
      | zero => exact fun _ => Or.inr (fun _ e => e)
      | succ k =>
        rw [iterate_succ_apply,hg.union_all h]
        exact origin_old h h.infinity k
    · exact origin_old h he
  · intro a b ha hb
    rw [Name.val_pair hg.1.inhabited]
    exact ha.pair hb h
  · intro a ha
    rw [Name.val_union hg.1]
    exact fun i => ha (i+1)

theorem hull_free (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hg : Generic G) {W : Mixed.Family} (hw : family W ∈ model (hull (seed M)) G)
    (hf : Mixed.FreeOn (reals M) W) : family W ∈ M ∨ W = genericFamily G := by
  have hs : ∀ z ∈ family W, z ∈ M := by
    intro z hz
    obtain ⟨X,hx,rfl⟩ := mem_family_iff.mp hz
    exact hf.subset hx
  rcases hull_origin h hm hc hg _ hw 0 hs with hold|hnew
  · exact Or.inl hold
  have he := family_sub.mp hnew
  right
  apply Set.Subset.antisymm _ he
  intro A ha
  exact ((hg.free h).either A (hf.subset ha)).resolve_right
    fun hb => ((hf.compl_iff (hf.subset ha)).mpr ha) (he hb)

end Idempotent_Ultrafilters.Universe
