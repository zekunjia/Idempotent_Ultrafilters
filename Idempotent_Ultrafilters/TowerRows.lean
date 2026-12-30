module

public import Idempotent_Ultrafilters.TowerClub
public import Idempotent_Ultrafilters.TowerCofinal

/-!
# Histories indexed by a continuous club enumeration

A successor history has a highest row. At a nonzero limit the next
club point is exactly the ceiling of the earlier heights, and hence
carries the ladder used to make the cofinal requests.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName

@[simp] theorem ht_state (a c g : V) (r Y : Set ℕ) :
    ht (ZFSet.pair a (state c g r Y)) = c := by
  simp [ht,state]

@[simp] theorem enumeration_state (a c g : V) (r Y : Set ℕ) :
    enumeration (ZFSet.pair a (state c g r Y)) = g := by
  simp [enumeration,state]

@[simp] theorem listed_state (a c g : V) (r Y : Set ℕ) :
    listed (ZFSet.pair a (state c g r Y)) = r := by
  simp [listed,state]

@[simp] theorem pool_state (a c g : V) (r Y : Set ℕ) :
    pool (ZFSet.pair a (state c g r Y)) = Y := by
  simp [pool,state]

namespace ClubEnumeration

variable {K C E i j : V} {f g : V → V}

theorem reflect (e : ClubEnumeration K C f) (ok : K.IsOrdinal) (hi : i ∈ K)
    (hj : j ∈ K) (p : f i ∈ f j) : i ∈ j := by
  rcases (ok.mem hi).mem_trichotomous (ok.mem hj) with lt | rfl | gt
  · exact lt
  · exact (ZFSet.mem_irrefl _ p).elim
  · exact (ZFSet.mem_asymm p (e.strict _ hi _ gt)).elim

theorem inj (e : ClubEnumeration K C f) (ok : K.IsOrdinal) (hi : i ∈ K)
    (hj : j ∈ K) (p : f i = f j) : i = j := by
  rcases (ok.mem hi).mem_trichotomous (ok.mem hj) with lt | eq | gt
  · have t := e.strict j hj i lt
    rw [p] at t
    exact (ZFSet.mem_irrefl _ t).elim
  · exact eq
  · have t := e.strict i hi j gt
    rw [p] at t
    exact (ZFSet.mem_irrefl _ t).elim

theorem nonzeroLimit (e : ClubEnumeration K C f) (hi : i ∈ K)
    (lim : NonzeroLimit i) : NonzeroLimit (f i) := by
  refine ⟨?_,fun t ht => ?_⟩
  · intro h
    apply lim.1
    exact (ZFSet.eq_empty _).mpr fun j hj => ZFSet.notMem_empty _ (h ▸ e.strict i hi j hj)
  · obtain ⟨j,hj,lt⟩ := e.continuous i hi lim t ht
    exact ⟨_,e.strict i hi j hj,lt⟩

theorem rows_ready (e : ClubEnumeration K C f) (ok : K.IsOrdinal) (club : Club K C)
    (ladders : ∀ c ∈ C, NonzeroLimit c → LadderAt E c)
    (fn : ∀ a ∈ K, Functional (g a))
    (cover : ∀ a ∈ K, ∀ j ∈ f a, ∃ n : ℕ, ZFSet.pair (nat n) j ∈ g a)
    (r Y : V → Set ℕ) (i : V) (hi : i ∈ K) :
    let F := graph i (fun a => state (f a) (g a) (r a) (Y a))
    Rows F ∧ Ready E F := by
  intro F
  let row (a : V) := ZFSet.pair a (state (f a) (g a) (r a) (Y a))
  have inF (z) : z ∈ F ↔ ∃ a ∈ i, row a = z := graph_mem_iff
  have prior (a) (ha : a ∈ i) := ok.mem_trans ha hi
  have ord (a) (ha : a ∈ K) := ok.mem (club.subset (e.mem a ha))
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (inF z).mp hz
    simpa only [row,ht_state] using ord a (prior a ha)
  · intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := (inF x).mp hx
    obtain ⟨b,hb,rfl⟩ := (inF y).mp hy
    simp only [row,ht_state] at eq
    exact congrArg row (e.inj ok (prior a ha) (prior b hb) eq)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (inF z).mp hz
    simpa only [row,enumeration_state] using fn a (prior a ha)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (inF z).mp hz
    simpa only [row,ht_state,enumeration_state] using cover a (prior a ha)
  · by_cases lim : NonzeroLimit i
    · refine Or.inr ⟨f i,ord i hi,⟨?_,?_⟩,ladders _ (e.mem i hi) (e.nonzeroLimit hi lim)⟩
      · intro z hz
        obtain ⟨a,ha,rfl⟩ := (inF z).mp hz
        simpa only [row,ht_state] using e.strict i hi a ha
      · intro t ht
        obtain ⟨a,ha,p⟩ := e.continuous i hi lim t ht
        exact ⟨row a,(inF _).mpr ⟨a,ha,rfl⟩,by simpa only [row,ht_state] using p⟩
    · left
      intro x hx
      obtain ⟨a,ha,_⟩ := (inF x).mp hx
      have ne : i ≠ ∅ := fun eq => ZFSet.notMem_empty _ (eq ▸ ha)
      have max : ∃ b ∈ i, ∀ u ∈ i, b ∉ u := by
        by_contra fail
        apply lim
        refine ⟨ne,fun b hb => ?_⟩
        by_contra h
        exact fail ⟨b,hb,fun u hu p => h ⟨u,hu,p⟩⟩
      obtain ⟨b,hb,last⟩ := max
      refine ⟨row b,(inF _).mpr ⟨b,hb,rfl⟩,fun y hy => ?_⟩
      obtain ⟨u,hu,rfl⟩ := (inF y).mp hy
      simp only [row,ht_state]
      rcases (ok.mem (prior u hu)).mem_trichotomous (ok.mem (prior b hb)) with lt | eq | gt
      · exact Or.inr (e.strict _ (prior b hb) _ lt)
      · exact Or.inl (congrArg f eq)
      · exact (last _ hu gt).elim

end ClubEnumeration

end Idempotent_Ultrafilters.Universe.Tower
