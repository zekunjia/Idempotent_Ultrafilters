module

public import Idempotent_Ultrafilters.RawReduction
public import Idempotent_Ultrafilters.TwoInputs
public import Idempotent_Ultrafilters.UniverseBand

/-!
# Sparse neighborhoods with an internal finite-to-one surjection

For a definable locally finite relation, choose centers whose padded
neighborhoods are strictly separated. On even centers each neighborhood is
sent to its own center. The odd centers are reserved for surjectivity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set Words
open scoped Classical

variable {M : Set V}

namespace Scatter

variable {R : ℕ → ℕ → Prop}

def Pad (R : ℕ → ℕ → Prop) (i n : ℕ) := n = i ∨ R i n

def Earlier (R : ℕ → ℕ → Prop) (i j : ℕ) :=
  ∀ n m, Pad R i n → Pad R j m → n < m

theorem next {D : Set ℕ} (hi : D.Infinite) (hr : FiniteNeighbors R) (i : ℕ) :
    ∃ j ∈ D, Earlier R i j := by
  have he : {n | Pad R i n}.Finite := (finite_singleton i).union (hr.1 i)
  obtain ⟨N,hN⟩ := he.bddAbove
  have hs := finite_Iic N
  have hf : (⋃ j ∈ Iic N, {m | R m j}).Finite := hs.biUnion fun j _ => hr.2 j
  obtain ⟨j,hj,hj'⟩ := hi.exists_notMem_finite (hs.union hf)
  refine ⟨j,hj,fun n m hn hm => lt_of_le_of_lt (hN hn) (lt_of_not_ge ?_)⟩
  intro hm'
  apply hj'
  rcases hm with rfl | e
  · exact Or.inl hm'
  · exact Or.inr (mem_biUnion hm' e)

theorem eq_def {k : ℕ} {a b : Env k → ℕ} (ha : Number M a) (hb : Number M b) :
    Definable M fun v => a v = b v :=
  eqNat ha hb

theorem pad_def (hr : Diagonal.BinaryTest M R) : Diagonal.BinaryTest M (Pad R) :=
  fun hi hn => (eq_def hn hi).or (hr hi hn)

theorem earlier_def (h : TransitiveZF M) (hr : Diagonal.BinaryTest M R) :
    Diagonal.BinaryTest M (Earlier R) := by
  intro k i j hi hj
  unfold Earlier
  apply allNat h
  apply allNat h
  have n := ((first M k).num h).lift
  have m := (first M (k+1)).num h
  exact (pad_def hr hi.lift.lift n).imp
    ((pad_def hr hj.lift.lift m).imp ((n.mem m).congr fun _ _ => nat_mem))

theorem chain (h : TransitiveZF M) (hc : DependentChoice M)
    {D : Set ℕ} (hd : D ∈ reals M) (hi : D.Infinite) (hr : FiniteNeighbors R)
    (ht : Diagonal.BinaryTest M R) : ∃ f : ℕ → ℕ, MapCode M f ∧ range f ⊆ D ∧
      ∀ i j, i < j → Earlier R (f i) (f j) := by
  have hp : real D ∈ M := hd
  obtain ⟨T,hT,he⟩ := relation_set h hp hp
    (R := fun x y => Earlier R (num x) (num y))
    (earlier_def h ht ((first M 1).num h) ((first M 0).num h).lift)
  have hs : Serial (real D) T := by
    intro x hx
    obtain ⟨j,hj,hej⟩ := next hi hr (num x)
    have hj' := mem_real.mpr hj
    exact ⟨nat j,hj',(he _).mpr ⟨x,hx,nat j,hj',by rwa [num_nat],rfl⟩⟩
  obtain ⟨i,hi'⟩ := hi.nonempty
  obtain ⟨s,hs,_,hm,hstep⟩ := hc _ hp _ hT hs (nat i) (mem_real.mpr hi')
  let f (n : ℕ) := num (s n)
  have e (n : ℕ) : nat (f n) = s n := nat_num (real_subset_omega _ (hm n))
  have step (n : ℕ) : Earlier R (f n) (f (n+1)) := by
    obtain ⟨x,_,y,_,hxy,hxy'⟩ := (he _).mp (hstep n)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hxy'
    exact hxy
  refine ⟨f,by unfold MapCode; rwa [show (fun n => nat (f n)) = s from funext e],?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact mem_real.mp ((e n).symm ▸ hm n)
  · intro r t hrt
    induction t, hrt using Nat.le_induction with
    | base => exact step r
    | succ t _ ih =>
      intro n m hn hm'
      exact lt_trans (ih n (f t) hn (Or.inl rfl)) (step t (f t) m (Or.inl rfl) hm')

variable {f : ℕ → ℕ}

def Assign (R : ℕ → ℕ → Prop) (f : ℕ → ℕ) (n i : ℕ) :=
  ((∃ j, f (j+j) = i) ∧ R i n) ∨ f (i+i+1) = n

theorem assign_def (h : TransitiveZF M) (ht : Diagonal.BinaryTest M R)
    (hf : MapCode M f) : Diagonal.BinaryTest M (Assign R f) := by
  intro k n i hn hi
  have e : Definable M fun v => ∃ j, f (j+j) = i v := by
    apply exNat h
    have j := (first M k).num h
    exact eq_def (apply_number h hf (plus h j j)) hi.lift
  exact (e.and (ht hi hn)).or (eq_def (apply_number h hf ((plus h hi hi).succ h)) hn)

theorem assign_unique (hs : ∀ i j, i < j → Earlier R (f i) (f j)) {n i j : ℕ}
    (hi : Assign R f n i) (hj : Assign R f n j) : i = j := by
  have unique {u v : ℕ} (hu : Pad R (f u) n) (hv : Pad R (f v) n) : u = v := by
    rcases lt_trichotomy u v with e | e | e
    · exact False.elim ((lt_irrefl n) (hs u v e n n hu hv))
    · exact e
    · exact False.elim ((lt_irrefl n) (hs v u e n n hv hu))
  rcases hi with ⟨⟨u,rfl⟩,hu⟩ | e <;> rcases hj with ⟨⟨v,rfl⟩,hv⟩ | d
  · exact congrArg f (unique (Or.inr hu) (Or.inr hv))
  · have := unique (Or.inr hu) (Or.inl d.symm)
    omega
  · have := unique (Or.inl e.symm) (Or.inr hv)
    omega
  · have := unique (Or.inl e.symm) (Or.inl d.symm)
    omega

/-- The identity on unused inputs contributes at most one extra element
to each fiber. The reserved odd centers supply a preimage of every number. -/
theorem decode (h : TransitiveZF M) (hr : FiniteNeighbors R)
    (ht : Diagonal.BinaryTest M R) (hf : MapCode M f)
    (hs : ∀ i j, i < j → Earlier R (f i) (f j)) :
    ∃ g : ℕ → ℕ, MapCode M g ∧ Function.Surjective g ∧ (∀ i, {n | g n = i}.Finite) ∧
      ∀ i j, Assign R f j i → g j = i := by
  let Q (n i : ℕ) := Assign R f n i ∨ (n = i ∧ ¬ ∃ j, Assign R f n j)
  have hq : Diagonal.BinaryTest M Q := by
    intro k n i hn hi
    have e : Definable M fun v => ∃ j, Assign R f (n v) j := by
      apply exNat h
      exact assign_def h ht hf hn.lift ((first M k).num h)
    exact (assign_def h ht hf hn hi).or ((eq_def hn hi).and e.neg)
  have he (n : ℕ) : ∃ i, Q n i := by
    by_cases e : ∃ j, Assign R f n j
    · obtain ⟨j,hj⟩ := e
      exact ⟨j,Or.inl hj⟩
    · exact ⟨n,Or.inr ⟨rfl,e⟩⟩
  let g := Diagonal.pick he
  have hg (n) : Q n (g n) := Diagonal.pick_spec he n
  have heq (i j) (hj : Assign R f j i) : g j = i := by
    rcases hg j with e | ⟨_,e⟩
    · exact assign_unique hs e hj
    · exact False.elim (e ⟨i,hj⟩)
  refine ⟨g,?_,fun i => ⟨_,heq i _ (Or.inr rfl)⟩,?_,heq⟩
  · have hm : Number M (fun v : Env 1 => g (num (v 0))) :=
      Diagonal.least h hq he ((first M 0).num h)
    obtain ⟨t,hm',et⟩ := hm.graph_mem h h.infinity
    unfold MapCode
    convert hm' using 1
    ext z
    rw [mem_omegaGraph,et]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨nat i,nat_mem_omega _,by simp⟩
    · rintro ⟨x,hx,eq⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by simpa only [num_nat] using eq⟩
  · intro i
    apply ((hr.1 i).union ((finite_singleton (f (i+i+1))).union (finite_singleton i))).subset
    intro n hn
    have e : Q n i := (show g n = i from hn) ▸ hg n
    rcases e with (⟨_,hy⟩ | hy) | ⟨hy,_⟩
    · exact Or.inl hy
    · exact Or.inr (Or.inl hy.symm)
    · exact Or.inr (Or.inr hy)

end Scatter

theorem scatter_relation (h : TransitiveZF M) (hc : DependentChoice M)
    {D : Set ℕ} (hd : D ∈ reals M) (hi : D.Infinite)
    {R : ℕ → ℕ → Prop} (hr : FiniteNeighbors R) (ht : Diagonal.BinaryTest M R) :
    ∃ r ∈ reals M, r ⊆ D ∧ r.Infinite ∧ ∃ g : ℕ → ℕ, MapCode M g ∧
      Function.Surjective g ∧ (∀ i, {n | g n = i}.Finite) ∧ ∀ i ∈ r, ∀ j, R i j → g j = i := by
  obtain ⟨f,hf,hsub,hs⟩ := Scatter.chain h hc hd hi hr ht
  obtain ⟨g,hg,hg',hfin,heq⟩ := Scatter.decode h hr ht hf hs
  let even (i : ℕ) := f (i+i)
  have hm : StrictMono f := fun i j hij => hs i j hij _ _ (Or.inl rfl) (Or.inl rfl)
  have he : Function.Injective even := by
    intro i j e
    have := hm.injective (show f (i+i) = f (j+j) from e)
    omega
  have x := (first M 1).num h
  have hy : Number M (fun v : Env 2 => even (num (v 0))) :=
    apply_number h (f := f) hf (plus h x x)
  refine ⟨range even,Diagonal.range_mem h hy,?_,infinite_range_of_injective he,g,hg,hg',hfin,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hsub (mem_range_self (i+i))
  · intro i e j hj
    exact heq i j (Or.inl ⟨e,hj⟩)

theorem scatter_surjective (h : TransitiveZF M) (hc : DependentChoice M)
    {D : Set ℕ} (hd : D ∈ reals M) (hi : D.Infinite) :
    ∃ r ∈ reals M, r ⊆ D ∧ r.Infinite ∧ ∃ g : ℕ → ℕ, MapCode M g ∧
      Function.Surjective g ∧ (∀ i, {n | g n = i}.Finite) ∧
      ∀ i ∈ r, ∀ j, Words.band D i j → g j = i := by
  apply scatter_relation h hc hd hi (Words.band_finite hi)
  intro k i j hi' hj
  have a : RealTerm M (fun _ : Env k => D) := Term.param hd
  exact band_def h a hi' hj

theorem scatter (h : TransitiveZF M) (hc : DependentChoice M)
    {D : Set ℕ} (hd : D ∈ reals M) (hi : D.Infinite) :
    ∃ r ∈ reals M, r ⊆ D ∧ r.Infinite ∧ ∃ g : ℕ → ℕ, MapCode M g ∧
      (∀ i, {n | g n = i}.Finite) ∧ ∀ i ∈ r, ∀ j, Words.band D i j → g j = i := by
  obtain ⟨r,hr,hs,hri,g,hg,_,hf,he⟩ := scatter_surjective h hc hd hi
  exact ⟨r,hr,hs,hri,g,hg,hf,he⟩

end Idempotent_Ultrafilters.Universe
