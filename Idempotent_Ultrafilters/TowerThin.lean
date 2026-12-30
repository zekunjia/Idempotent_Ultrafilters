module

public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.UniverseInfinite

/-! # Deterministic simultaneous decision and selection

First take the positive side of the decision whenever it is infinite.
A real, whether or not it codes a function, also specifies a table of
binary rows. Prefer the first infinite equality class of rows, falling
back to least representatives when all classes are finite. Both steps
are uniform in the input sets and use no well-order of the reals. -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Tower

open ForcingName Set
open scoped Classical

noncomputable section

variable {M : Set V} {X r : Set ℕ} {k : ℕ}

def side (X r : Set ℕ) := {i ∈ X | i ∈ r ↔ (X ∩ r).Infinite}

def row (r : Set ℕ) (i : ℕ) := {j | Bases.cell i j ∈ r}

def sameRow (A r : Set ℕ) (i : ℕ) := {j ∈ A | row r j = row r i}

def firstLarge (A r : Set ℕ) (i : ℕ) :=
  (sameRow A r i).Infinite ∧ ∀ j < i, ¬ (sameRow A r j).Infinite

def leaders (A r : Set ℕ) := {i ∈ A | ∀ j ∈ A, row r j = row r i → i ≤ j}

def chooseRows (A r : Set ℕ) :=
  {m | (∃ i, firstLarge A r i ∧ m ∈ sameRow A r i) ∨
    (¬ ∃ i, (sameRow A r i).Infinite) ∧ m ∈ leaders A r}

def thin (X r : Set ℕ) := chooseRows (side X r) r

private theorem side_infinite (hx : X.Infinite) (r : Set ℕ) : (side X r).Infinite := by
  by_cases h : (X ∩ r).Infinite
  · apply h.mono
    exact fun _ a => ⟨a.1,iff_of_true a.2 h⟩
  · apply (hx.sdiff (not_infinite.mp h)).mono
    exact fun _ a => ⟨a.1,iff_of_false (fun t => a.2 ⟨a.1,t⟩) h⟩

private theorem chooseRows_subset (A r : Set ℕ) : chooseRows A r ⊆ A := by
  rintro m (⟨i,_,b⟩|⟨_,b⟩)
  · exact b.1
  · exact b.1

theorem thin_subset (X r : Set ℕ) : thin X r ⊆ X :=
  fun _ e => (chooseRows_subset (side X r) r e).1

theorem thin_decides (X r : Set ℕ) : thin X r ⊆ r ∨ thin X r ⊆ rᶜ := by
  by_cases a : (X ∩ r).Infinite
  · exact Or.inl fun _ e => (chooseRows_subset (side X r) r e).2.mpr a
  · exact Or.inr fun _ e t => a ((chooseRows_subset (side X r) r e).2.mp t)

private theorem large_case (A r : Set ℕ) (a : ∃ i, (sameRow A r i).Infinite) :
    chooseRows A r = sameRow A r (Nat.find a) := by
  have t : firstLarge A r (Nat.find a) := ⟨Nat.find_spec a,fun _ b => Nat.find_min a b⟩
  refine Subset.antisymm ?_ (fun _ e => Or.inl ⟨_,t,e⟩)
  rintro m (⟨i,b,e⟩|⟨z,_⟩)
  · have u : Nat.find a = i := le_antisymm (Nat.find_min' a b.1)
      (le_of_not_gt fun d => b.2 _ d t.1)
    rwa [u]
  · exact (z a).elim

private theorem small_case (A r : Set ℕ) (a : ¬ ∃ i, (sameRow A r i).Infinite) :
    chooseRows A r = leaders A r := by
  refine Subset.antisymm ?_ (fun _ e => Or.inr ⟨a,e⟩)
  rintro m (⟨i,b,_⟩|⟨_,e⟩)
  · exact (a ⟨i,b.1⟩).elim
  · exact e

private theorem chooseRows_infinite {A : Set ℕ} (ha : A.Infinite) (r : Set ℕ) :
    (chooseRows A r).Infinite := by
  by_cases a : ∃ i, (sameRow A r i).Infinite
  · rw [large_case _ _ a]
    exact Nat.find_spec a
  rw [small_case _ _ a]
  intro ht
  have b (i) : (sameRow A r i).Finite := not_infinite.mp (fun t => a ⟨i,t⟩)
  apply ha
  apply (ht.biUnion (fun i _ => b i)).subset
  intro m hm
  have e : ∃ i, i ∈ A ∧ row r i = row r m := ⟨m,hm,rfl⟩
  obtain ⟨h,d⟩ := Nat.find_spec e
  have c : Nat.find e ∈ leaders A r :=
    ⟨h,fun i hi u => Nat.find_min' e ⟨hi,u.trans d⟩⟩
  exact mem_biUnion c ⟨hm,d.symm⟩

theorem thin_infinite (hx : X.Infinite) (r : Set ℕ) : (thin X r).Infinite :=
  chooseRows_infinite (side_infinite hx r) r

private theorem row_eq {f : ℕ → ℕ} {i j : ℕ} :
    row (codeGraph f) i = row (codeGraph f) j ↔ f i = f j := by
  have e (n : ℕ) : row (codeGraph f) n = {f n} :=
    Set.ext fun _ => cell_mem.trans eq_comm
  rw [e,e,singleton_eq_singleton_iff]

theorem thin_select (X : Set ℕ) (f : ℕ → ℕ) :
    (∃ c, ∀ n ∈ thin X (codeGraph f), f n = c) ∨ InjOn f (thin X (codeGraph f)) := by
  unfold thin
  by_cases a : ∃ i, (sameRow (side X (codeGraph f)) (codeGraph f) i).Infinite
  · rw [large_case _ _ a]
    exact Or.inl ⟨f (Nat.find a),fun _ e => row_eq.mp e.2⟩
  · rw [small_case _ _ a]
    exact Or.inr fun _ e _ d q =>
      le_antisymm (e.2 _ d.1 (row_eq.mpr q.symm)) (d.2 _ e.1 (row_eq.mpr q))

variable {a b : Env k → Set ℕ} {i : Env k → ℕ}

private theorem side_term (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M (fun v => side (a v) (b v)) := by
  have m := (first M k).num h
  have x := FilterTest.digit m ha.weaken
  have y := FilterTest.digit m hb.weaken
  have d : RealTerm M (fun v => a v ∩ b v) :=
    realAbstraction h (fun v n => n ∈ a v ∧ n ∈ b v) (x.and y)
  exact realAbstraction h (fun v n => n ∈ a v ∧ (n ∈ b v ↔ (a v ∩ b v).Infinite))
    (x.and (y.iff (infinite_def h d.weaken)))

private theorem row_term (h : TransitiveZF M) (hb : RealTerm M b) (hi : Number M i) :
    RealTerm M (fun v => row (b v) (i v)) :=
  realAbstraction h (fun v j => Bases.cell (i v) j ∈ b v)
    (FilterTest.digit (numbered h hi.lift ((first M k).num h)) hb.weaken)

private theorem sameRow_term (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b)
    (hi : Number M i) : RealTerm M (fun v => sameRow (a v) (b v) (i v)) := by
  have m := (first M k).num h
  apply realAbstraction h (fun v j => j ∈ a v ∧ row (b v) j = row (b v) (i v))
  exact (FilterTest.digit m ha.weaken).and
    (((row_term h hb.weaken m).eq (row_term h hb hi).weaken).congr fun _ _ => real_inj.eq_iff)

private theorem firstLarge_def (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b)
    (hi : Number M i) : Definable M (fun v => firstLarge (a v) (b v) (i v)) := by
  apply (infinite_def h (sameRow_term h ha hb hi)).and
  apply allNat h
  have j := (first M k).num h
  exact ((j.mem hi.lift).congr fun _ _ => nat_mem).imp
    (infinite_def h (sameRow_term h ha.weaken hb.weaken j)).neg

private theorem leaders_term (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M (fun v => leaders (a v) (b v)) := by
  have i := (first M k).num h
  apply realAbstraction h (fun v n => n ∈ a v ∧ ∀ j ∈ a v, row (b v) j = row (b v) n → n ≤ j)
  apply (FilterTest.digit i ha.weaken).and
  apply allNat h
  have j := (first M (k+1)).num h
  apply (FilterTest.digit j ha.weaken.weaken).imp
  apply (((row_term h hb.weaken.weaken j).eq (row_term h hb.weaken i).weaken).congr
    fun _ _ => real_inj.eq_iff).imp
  exact (j.mem i.lift).neg.congr fun _ _ => by simp

private theorem chooseRows_term (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M (fun v => chooseRows (a v) (b v)) := by
  unfold chooseRows
  apply realAbstraction h
  have m := (first M k).num h
  have i := (first M (k+1)).num h
  have x := ha.weaken.weaken
  have y := hb.weaken.weaken
  apply Definable.or
  · apply exNat h
    exact (firstLarge_def h x y i).and (FilterTest.digit m.lift (sameRow_term h x y i))
  · apply Definable.and _ (FilterTest.digit m (leaders_term h ha hb).weaken)
    apply Definable.neg
    apply exNat h
    exact infinite_def h (sameRow_term h x y i)

theorem thin_term (h : TransitiveZF M) (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M (fun v => thin (a v) (b v)) :=
  chooseRows_term h (side_term h ha hb) hb

theorem thin_mem (h : TransitiveZF M) (hx : X ∈ reals M) (hr : r ∈ reals M) :
    thin X r ∈ reals M :=
  (thin_term h (a := fun _ : Env 0 => X) (b := fun _ => r) (Term.param hx)
    (Term.param hr)).closed Fin.elim0 (fun i => Fin.elim0 i)

end

end Idempotent_Ultrafilters.Universe.Tower
