module

public import Idempotent_Ultrafilters.ArrayOrder
public import Idempotent_Ultrafilters.TowerRequest
public import Idempotent_Ultrafilters.UniverseAlgebra

/-!
# Recovering a selective ultrafilter and a well-order from a tower

The filter consists of the internal sets containing some reservoir
modulo finitely many points. The graph alone certifies its internality.
The listed coordinates of the same graph separately yield a well-order
in any model in which they exhaust the reals.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set

variable {M : Set V} {K : V} {f : V → V} {A r : V → Set ℕ}

def generated (M : Set V) (K : V) (A : V → Set ℕ) : Mixed.Family :=
  {X ∈ reals M | ∃ i ∈ K, (A i \ X).Finite}

theorem generated_mem (h : TransitiveZF M) (mf : graph K f ∈ M)
    (pools : ∀ i ∈ K, pool (ZFSet.pair i (f i)) = A i) :
    family (generated M K A) ∈ M := by
  apply byRule h (fun X => ∃ i ∈ K, (A i \ X).Finite)
  have d : Definable M fun v : Env 1 =>
      ∃ a ∈ graph K f, (pool a \ asReal (v 0)).Finite := by
    apply bex h (Term.param mf)
    exact almost_def h (pool_term h (first M 1)) ((first M 0).toReal h).weaken
  apply d.congr
  intro v _
  constructor
  · rintro ⟨a,ha,t⟩
    obtain ⟨i,hi,rfl⟩ := graph_mem_iff.mp ha
    exact ⟨i,hi,by rwa [← pools i hi]⟩
  · rintro ⟨i,hi,t⟩
    exact ⟨_,pair_mem_graph.mpr ⟨hi,rfl⟩,by rw [pools i hi]; exact t⟩

private theorem almost_trans {X Y Z : Set ℕ} (a : (X \ Y).Finite) (b : (Y \ Z).Finite) :
    (X \ Z).Finite := by
  apply (a.union b).subset
  rintro n ⟨hx,hz⟩
  by_cases hy : n ∈ Y
  · exact Or.inr ⟨hy,hz⟩
  · exact Or.inl ⟨hx,hy⟩

theorem generated_base (h : TransitiveZF M) (ok : K.IsOrdinal) (ne : ∃ j, j ∈ K)
    (inf : ∀ i ∈ K, (A i).Infinite)
    (down : ∀ i ∈ K, ∀ j ∈ i, (A i \ A j).Finite) :
    FreeBase (reals M) (generated M K A) := by
  obtain ⟨k,hk⟩ := ne
  refine ⟨fun _ e => e.1,⟨univ_real h,k,hk,by simp⟩,?_,?_,?_,?_⟩
  · rintro ⟨_,i,hi,fin⟩
    exact inf i hi (by simpa using fin)
  · rintro X Y ⟨_,i,hi,fin⟩ my sub
    exact ⟨my,i,hi,fin.subset (sdiff_subset_sdiff_right sub)⟩
  · rintro X Y ⟨mx,i,hi,x⟩ ⟨my,j,hj,y⟩
    refine ⟨inter_mem_reals h mx my,?_⟩
    rcases (ok.mem hi).mem_trichotomous (ok.mem hj) with ij|rfl|ji
    · exact ⟨j,hj,by rw [sdiff_inter]; exact (almost_trans (down j hj i ij) x).union y⟩
    · exact ⟨i,hi,by rw [sdiff_inter]; exact x.union y⟩
    · exact ⟨i,hi,by rw [sdiff_inter]; exact x.union (almost_trans (down i hi j ji) y)⟩
  · intro n
    exact ⟨tail_mem_reals h n,k,hk,(finite_Iio n).subset fun _ e => Nat.lt_of_not_ge e.2⟩

/-- The real requirements suffice to test both subsets and functions.
Internality of each reservoir follows from the graph coordinates. -/
theorem filter_exists (h : TransitiveZF M) (ok : K.IsOrdinal) (mf : graph K f ∈ M)
    (pools : ∀ i ∈ K, pool (ZFSet.pair i (f i)) = A i)
    (inf : ∀ i ∈ K, (A i).Infinite)
    (down : ∀ i ∈ K, ∀ j ∈ i, (A i \ A j).Finite)
    (dec : ∀ i ∈ K, A i ⊆ r i ∨ A i ⊆ (r i)ᶜ)
    (sel : ∀ i ∈ K, ∀ g : ℕ → ℕ, r i = codeGraph g →
      (∃ c, ∀ n ∈ A i, g n = c) ∨ InjOn g (A i))
    (onto : ∀ X ∈ reals M, ∃ i ∈ K, r i = X) :
    ∃ p : Mixed.Family, family p ∈ M ∧ SelectiveOn M p ∧ ∀ i ∈ K, A i ∈ p := by
  obtain ⟨k,hk,_⟩ := onto _ (univ_real h)
  have base := generated_base h ok ⟨k,hk⟩ inf down
  have mem (i : V) (hi : i ∈ K) : A i ∈ generated M K A := by
    refine ⟨?_,i,hi,by simp⟩
    rw [← pools i hi]
    have m := h.transitive mf (pair_mem_graph.mpr ⟨hi,rfl⟩)
    exact (pool_term h (Term.param m)).closed Fin.elim0 (fun j => Fin.elim0 j)
  refine ⟨_,generated_mem h mf pools,⟨base.freeOn ?_,?_⟩,mem⟩
  · intro X mx
    obtain ⟨i,hi,rfl⟩ := onto X mx
    exact (dec i hi).imp (base.upward (mem _ hi) mx)
      (base.upward (mem _ hi) (compl_mem_reals h mx))
  · intro g mg
    obtain ⟨i,hi,e⟩ := onto _ (numeric_real h mg)
    exact ⟨_,mem i hi,sel i hi g e⟩

theorem listed_term (h : TransitiveZF M) {k : ℕ} {a : Env k → V} (ha : Term M a) :
    RealTerm M fun v => listed (a v) :=
  ((((ha.rightPart h).rightPart h).rightPart h).leftPart h).toReal h

private theorem ordinal_index (h : TransitiveZF M) (mk : K ∈ M) (ok : K.IsOrdinal) :
    ∃ L ∈ M, IndexOrder M K L := by
  obtain ⟨L,ml,e⟩ := relation_set h mk mk (R := fun a b => a ⊆ b)
    (Tower.sub h (first M 1) (first M 0).weaken)
  have le {a b : V} (ha : a ∈ K) (hb : b ∈ K) : ZFSet.pair a b ∈ L ↔ a ⊆ b := by
    rw [e]
    constructor
    · rintro ⟨_,_,_,_,s,eq⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
      exact s
    · exact fun s => ⟨a,ha,b,hb,s,rfl⟩
  refine ⟨L,ml,⟨?_,?_,?_⟩⟩
  · intro a ha b hb u v
    exact subset_antisymm ((le ha hb).mp u) ((le hb ha).mp v)
  · intro a ha b hb c hc u v
    exact (le ha hc).mpr fun _ t => (le hb hc).mp v ((le ha hb).mp u t)
  · intro B _ sub ne
    obtain ⟨a,ha,min⟩ := ZFSet.mem_wf.has_min {x : V | x ∈ B} ne
    exact ⟨a,ha,fun b hb => (le (sub ha) (sub hb)).mpr
      (((ok.mem (sub hb)).notMem_iff_subset (ok.mem (sub ha))).mp (min b hb))⟩

/-- The ordinal domain is recovered by projection, so membership of the
whole graph suffices even without a separate domain hypothesis. -/
theorem orders_reals (h : TransitiveZF M) (ok : K.IsOrdinal) (mf : graph K f ∈ M)
    (list : ∀ i ∈ K, listed (ZFSet.pair i (f i)) = r i)
    (onto : ∀ X ∈ reals M, ∃ i ∈ K, r i = X) : OrdersReals M := by
  obtain ⟨D,md,ed⟩ := ((first M 0).leftPart h).image h mf
  have mk : K ∈ M := by
    have eq : D = K := by
      ext i
      rw [ed]
      constructor
      · rintro ⟨a,ha,e⟩
        obtain ⟨j,hj,rfl⟩ := graph_mem_iff.mp ha
        rw [← e,leftPart_pair]
        exact hj
      · exact fun hi => ⟨_,pair_mem_graph.mpr ⟨hi,rfl⟩,leftPart_pair _ _⟩
    exact eq ▸ md
  obtain ⟨L,ml,o⟩ := ordinal_index h mk ok
  let F (i : V) := real (listed (ZFSet.pair i (applyGraph (graph K f) i)))
  have t : Endomap M F := fun hi => listed_term h
    (hi.pair ((Term.param mf).app hi h (fun _ _ => graph.fn _ _)) h)
  apply o.orders_image h mk ml (reals_mem h) t
  intro a ha
  obtain ⟨X,mx,rfl⟩ := mem_family_iff.mp ha
  obtain ⟨i,hi,ei⟩ := onto _ mx
  exact ⟨i,hi,by simp only [F,graph.apply f hi,list i hi,ei]⟩

end Idempotent_Ultrafilters.Universe.Tower
