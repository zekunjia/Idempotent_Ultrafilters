module

public import Idempotent_Ultrafilters.RawGather
public import Idempotent_Ultrafilters.UniverseChoice
public import Idempotent_Ultrafilters.UniverseDiagonal
public import Idempotent_Ultrafilters.UniverseGeneric
public import Idempotent_Ultrafilters.UniverseThin

/-!
# Separating two families of finite fibers inside a transitive model

Adjoin the index itself to each union of fibers. This makes strict separation
transitive, even at values omitted by both maps. A path of separated fibers
gives an increasing sequence; the least block still reaching a given point
is a monotone simultaneous decoder. Both graphs are internal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set
open scoped Classical

variable {M : Set V} {a b : ℕ → ℕ}

namespace Blocks

def AtIndex (a b : ℕ → ℕ) (i n : ℕ) := n = i ∨ a n = i ∨ b n = i

def Before (a b : ℕ → ℕ) (i j : ℕ) :=
  ∀ n m, AtIndex a b i n → AtIndex a b j m → n < m

theorem later (fa : ∀ i, {n | a n = i}.Finite) (fb : ∀ i, {n | b n = i}.Finite)
    (p : Reservoir M) (i : ℕ) : ∃ j ∈ p.val, Before a b i j := by
  have hi : {n | AtIndex a b i n}.Finite :=
    (finite_singleton i).union ((fa i).union (fb i))
  obtain ⟨N,hN⟩ := hi.bddAbove
  have hs := finite_Iic N
  obtain ⟨j,hj,he⟩ := p.inf.exists_notMem_finite (hs.union ((hs.image a).union (hs.image b)))
  refine ⟨j,hj,fun n m hn hm => lt_of_le_of_lt (hN hn) (lt_of_not_ge ?_)⟩
  intro hm'
  apply he
  rcases hm with rfl | e | e
  · exact Or.inl hm'
  · exact Or.inr (Or.inl ⟨m,hm',e⟩)
  · exact Or.inr (Or.inr ⟨m,hm',e⟩)

theorem atIndex_def (h : TransitiveZF M) (ha : omegaGraph (fun i => nat (a i)) ∈ M)
    (hb : omegaGraph (fun i => nat (b i)) ∈ M) : Diagonal.BinaryTest M (AtIndex a b) := by
  intro k i n hi hn
  have test {x : Env k → ℕ} (hx : Number M x) : Definable M (fun v => x v = i v) :=
    (hx.eq hi).congr fun _ _ => nat_inj.eq_iff
  exact (test hn).or ((test (apply_number h ha hn)).or (test (apply_number h hb hn)))

theorem before_def (h : TransitiveZF M) (ha : omegaGraph (fun i => nat (a i)) ∈ M)
    (hb : omegaGraph (fun i => nat (b i)) ∈ M) : Diagonal.BinaryTest M (Before a b) := by
  intro k i j hi hj
  unfold Before
  apply allNat h
  apply allNat h
  have n := ((first M k).num h).lift
  have m := (first M (k+1)).num h
  exact (atIndex_def h ha hb hi.lift.lift n).imp
    ((atIndex_def h ha hb hj.lift.lift m).imp ((n.mem m).congr fun _ _ => nat_mem))

theorem chain (h : TransitiveZF M) (hc : DependentChoice M)
    (ha : omegaGraph (fun n => nat (a n)) ∈ M) (hb : omegaGraph (fun n => nat (b n)) ∈ M)
    (fa : ∀ i, {n | a n = i}.Finite) (fb : ∀ i, {n | b n = i}.Finite)
    (p : Reservoir M) : ∃ f : ℕ → ℕ, omegaGraph (fun n => nat (f n)) ∈ M ∧
      range f ⊆ p.val ∧ ∀ i j, i < j → Before a b (f i) (f j) := by
  have hp : real p.val ∈ M := p.mem
  obtain ⟨R,hR,hr⟩ := relation_set h hp hp
    (R := fun x y => Before a b (num x) (num y))
    (before_def h ha hb ((first M 1).num h) ((first M 0).num h).lift)
  have ht : Serial (real p.val) R := by
    intro x hx
    obtain ⟨j,hj,he⟩ := later fa fb p (num x)
    have hj' := mem_real.mpr hj
    exact ⟨nat j,hj',(hr _).mpr ⟨x,hx,nat j,hj',by rwa [num_nat],rfl⟩⟩
  obtain ⟨i,hi⟩ := p.inf.nonempty
  obtain ⟨s,hs,_,hm,hd⟩ := hc _ hp _ hR ht (nat i) (mem_real.mpr hi)
  let f (n : ℕ) := num (s n)
  have e (n : ℕ) : nat (f n) = s n := nat_num (real_subset_omega _ (hm n))
  have step (n : ℕ) : Before a b (f n) (f (n+1)) := by
    obtain ⟨x,_,y,_,hxy,he⟩ := (hr _).mp (hd n)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp he
    exact hxy
  refine ⟨f,by rwa [show (fun n => nat (f n)) = s from funext e],?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact mem_real.mp ((e n).symm ▸ hm n)
  · intro r t hrt
    induction t, hrt using Nat.le_induction with
    | base => exact step r
    | succ t _ ih =>
      intro n m hn hm'
      exact lt_trans (ih n (f t) hn (Or.inl rfl)) (step t (f t) m (Or.inl rfl) hm')

theorem decoder (h : TransitiveZF M) (ha : omegaGraph (fun i => nat (a i)) ∈ M)
    (hb : omegaGraph (fun i => nat (b i)) ∈ M) {f : ℕ → ℕ}
    (hf : omegaGraph (fun n => nat (f n)) ∈ M) (hm : StrictMono f)
    (hs : ∀ i j, i < j → Before a b (f i) (f j)) :
    ∃ k : ℕ → ℕ, omegaGraph (fun n => nat (k n)) ∈ M ∧ Monotone k ∧
      ∀ n i, AtIndex a b (f i) n → k n = i := by
  let P (n i : ℕ) := ∃ m, n ≤ m ∧ AtIndex a b (f i) m
  have hp : Diagonal.BinaryTest M P := by
    intro k n i hn hi
    unfold P
    apply exNat h
    have m := (first M k).num h
    exact (Diagonal.le hn.lift m).and (atIndex_def h ha hb (apply_number h hf hi.lift) m)
  have he (n : ℕ) : ∃ i, P n i := ⟨n,f n,hm.id_le n,Or.inl rfl⟩
  let k := Diagonal.pick he
  have hk : Number M (fun v : Env 1 => k (num (v 0))) :=
    Diagonal.least h hp he ((first M 0).num h)
  refine ⟨k,?_,?_,?_⟩
  · obtain ⟨g,hg,eg⟩ := hk.graph_mem h h.infinity
    convert hg using 1
    ext z
    rw [mem_omegaGraph,eg]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨nat i,nat_mem_omega _,by simp⟩
    · rintro ⟨x,hx,eq⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by simpa only [num_nat] using eq⟩
  · intro n m hnm
    obtain ⟨u,hu,hu'⟩ := Diagonal.pick_spec he m
    exact Nat.find_min' (he n) (m := k m) ⟨u,hnm.trans hu,hu'⟩
  · intro n i hi
    apply le_antisymm (Nat.find_min' (he n) (m := i) ⟨n,le_rfl,hi⟩)
    apply le_of_not_gt
    intro hkn
    obtain ⟨m,hmn,hm'⟩ := Diagonal.pick_spec he n
    exact (hs (k n) i hkn m n hm' hi).not_ge hmn

end Blocks

/-- Thin the available indices to a sequence on which two finite-to-one maps
admit a common monotone block decoder, with both graphs in the model. -/
theorem thin_fibers (h : TransitiveZF M) (hc : DependentChoice M) {a b : ℕ → ℕ}
    (ha : omegaGraph (fun n => nat (a n)) ∈ M) (hb : omegaGraph (fun n => nat (b n)) ∈ M)
    (fa : ∀ i, {n | a n = i}.Finite) (fb : ∀ i, {n | b n = i}.Finite)
    (p : Reservoir M) : ∃ f k : ℕ → ℕ,
      omegaGraph (fun n => nat (f n)) ∈ M ∧ omegaGraph (fun n => nat (k n)) ∈ M ∧
      StrictMono f ∧ Set.range f ⊆ p.val ∧ Monotone k ∧
      (∀ n i, a n = f i → k n = i) ∧ (∀ n i, b n = f i → k n = i) := by
  obtain ⟨f,hf,hp,hs⟩ := Blocks.chain h hc ha hb fa fb p
  have hm : StrictMono f := fun i j hij => hs i j hij _ _ (Or.inl rfl) (Or.inl rfl)
  obtain ⟨k,hk,hmk,he⟩ := Blocks.decoder h ha hb hf hm hs
  exact ⟨f,k,hf,hk,hm,hp,hmk,fun n i e => he n i (Or.inr (Or.inl e)),
    fun n i e => he n i (Or.inr (Or.inr e))⟩

end Idempotent_Ultrafilters.Universe
