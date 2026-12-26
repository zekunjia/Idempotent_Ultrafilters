module

public import Idempotent_Ultrafilters.UniverseOrigin
public import Idempotent_Ultrafilters.UniverseSumfree

/-! # How far adjoining a generic family and closing under pairs and unions goes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName ForcingName.Formula Set

variable {M : Set V} {G : Set (Reservoir M)}

theorem hull_old (h : TransitiveZF M) (hm : M.Countable) (hg : Generic G) :
    M ⊆ model (hull (seed M)) G :=
  fun x hx => ⟨_,hull_start ((seed_names h hm).ground x hx),Name.val_ground hg.1.inhabited _⟩

theorem hull_new (h : TransitiveZF M) (hm : M.Countable) (hg : Generic G) :
    family (genericFamily G) ∈ model (hull (seed M)) G := by
  obtain ⟨y,hy,he⟩ := (seed_names h hm).adds hg
  exact ⟨y,hull_start hy,he⟩

theorem hull_idempotent_iff (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hg : Generic G) : HasIdempotent (model (hull (seed M)) G) ↔ HasIdempotent M := by
  unfold HasIdempotent
  rw [← hull_reals h hm hc hg]
  constructor
  · rintro ⟨W,hw,hf,hi⟩
    rcases hull_free h hm hc hg hw hf with e|rfl
    · exact ⟨W,e,hf,hi⟩
    exact (hg.not_idempotent h hi).elim
  · exact fun ⟨W,hw,hf,hi⟩ => ⟨W,hull_old h hm hg hw,hf,hi⟩

theorem hull_piece (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hg : Generic G) {x : V} (hx : x ∈ model (hull (seed M)) G)
    (hs : x ⊆ family (genericFamily G)) (hn : ¬ family (genericFamily G) ⊆ x) : x ∈ M := by
  apply (hull_origin h hm hc hg x hx 0 ?_).resolve_right hn
  intro z hz
  obtain ⟨A,⟨p,_,rfl⟩,rfl⟩ := mem_family_iff.mp (hs hz)
  exact p.mem

/-- Even cutting the new family according to membership of zero cannot
produce both pieces in the closure. Each proper piece there would have
to be old, so their union would have to be old. -/
theorem hull_not_separate (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M)
    (hg : Generic G) : ¬ Separate (model (hull (seed M)) G) := by
  intro hs
  have ht := hull_new h hm hg
  let v : Fin 1 → V := fun _ => nat 0
  have hv : ∀ i, v i ∈ model (hull (seed M)) G := fun _ =>
    hull_old h hm hg (nat_mem_model h 0)
  obtain ⟨a,ha,ea⟩ := hs 1 (.mem 1 0) v hv _ ht
  obtain ⟨b,hb,eb⟩ := hs 1 (.neg (.mem 1 0)) v hv _ ht
  have eA (z) : z ∈ a ↔ z ∈ family (genericFamily G) ∧ nat 0 ∈ z := ea z
  have eB (z) : z ∈ b ↔ z ∈ family (genericFamily G) ∧ nat 0 ∉ z := eb z
  have hA : a ∈ M := by
    apply hull_piece h hm hc hg ha (fun z hz => ((eA z).mp hz).1)
    intro e
    have hh := ((eA _).mp (e (mem_family.mpr ((hg.base h).tails 1)))).2
    exact (Nat.not_succ_le_zero 0) (mem_real.mp hh)
  have hB : b ∈ M := by
    apply hull_piece h hm hc hg hb (fun z hz => ((eB z).mp hz).1)
    intro e
    exact ((eB _).mp (e (mem_family.mpr (hg.free h).univ))).2 (mem_real.mpr (mem_univ _))
  have eq : family (genericFamily G) = a ∪ b := by
    ext z
    rw [ZFSet.mem_union,eA,eB]
    tauto
  apply hg.new h
  rw [eq]
  exact h.unions _ (h.pairing _ hA _ hB)

theorem fragment (h : TransitiveZF M) (hm : M.Countable) (hc : DependentChoice M) :
    ∃ N : Set V, N.Countable ∧ M ⊆ N ∧ reals M = reals N ∧
      (∀ x ∈ N, ∀ y ∈ x, y ∈ N) ∧
      (∀ x ∈ N, ∀ y ∈ N, ({x,y} : V) ∈ N) ∧ (∀ x ∈ N, ZFSet.sUnion x ∈ N) ∧
      HasFree N ∧ (HasIdempotent N ↔ HasIdempotent M) ∧ ¬ Separate N := by
  have hU := (tailFamily_base h).subset (tailFamily_base h).univ
  obtain ⟨G,hg,_⟩ := exists_generic hm ⟨_,hU,infinite_univ⟩
  let N := model (hull (seed M)) G
  have hs := hull_reals h hm hc hg
  refine ⟨N,(hull_countable (seed_countable hm)).image _,hull_old h hm hg,hs,
    fun _ hx _ hy => (hull_hereditary (seed_hereditary h)).transitive hx hy,
    ?_,?_,⟨_,hull_new h hm hg,hs ▸ hg.free h⟩,hull_idempotent_iff h hm hc hg,
    hull_not_separate h hm hc hg⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,hull_pair hx hy,Name.val_pair hg.1.inhabited x y⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hull_union hx,Name.val_union hg.1 x⟩

end Idempotent_Ultrafilters.Universe
