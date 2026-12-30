module

public import Idempotent_Ultrafilters.FefermanBlocks
public import Idempotent_Ultrafilters.PrimaryZFPairing

/-! # Packing a finite block into a fresh column by two involutions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman.Pack

open ForcingName Collapse
open scoped Classical

variable {M : Set V}

/-- The spare row is k, the auxiliary row is d. Only columns at
or beyond the cut l are moved, so a finite condition can be retained. -/
def fetch (k n d l : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = d ∧ l ≤ x.2 then (k,Nat.pair n x.2)
  else if x.1 = k ∧ x.2.unpair.1 = n ∧ l ≤ x.2.unpair.2 then (d,x.2.unpair.2)
  else x

def protectedAt (c : V) (k n i j : ℕ) : Prop :=
  alphabet i ∈ c ∨ (i = k ∧ j.unpair.1 < n)

def target (c : V) (k n d l i j : ℕ) : Prop :=
  i < d ∧ l ≤ j ∧ ¬protectedAt c k n i j

/-- All selected target cells are paired off with distinct auxiliary
cells. This also handles a target block containing the spare row. -/
noncomputable def place (c : V) (k n d l : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 = d ∧ target c k n d l x.2.unpair.1 x.2.unpair.2 then x.2.unpair
  else if target c k n d l x.1 x.2 then (d,Nat.pair x.1 x.2)
  else x

variable {k n d l i j : ℕ} {c : V}

theorem right_le (j : ℕ) : j.unpair.2 ≤ j := by
  simpa only [Nat.pair_unpair] using Nat.right_le_pair j.unpair.1 j.unpair.2

theorem fetch_twice (kd : k < d) : Function.Involutive (fetch k n d l) := by
  rintro ⟨i,j⟩
  unfold fetch
  dsimp only
  by_cases a : i = d ∧ l ≤ j
  · rcases a with ⟨rfl,s⟩
    simp [s,kd.ne]
  by_cases b : i = k ∧ j.unpair.1 = n ∧ l ≤ j.unpair.2
  · rcases b with ⟨rfl,rfl,t⟩
    simp [kd.ne,t]
  simp [a,b]

theorem place_twice : Function.Involutive (place c k n d l) := by
  rintro ⟨i,j⟩
  unfold place
  dsimp only
  by_cases a : i = d ∧ target c k n d l j.unpair.1 j.unpair.2
  · rcases a with ⟨rfl,t⟩
    simp [t,t.1.ne]
  by_cases b : target c k n d l i j
  · simp [b,b.1.ne]
  simp [a,b]

theorem fetch_bound (kd : k < d) (i j : ℕ) (e : d+1 ≤ i) :
    fetch k n d l (i,j) = (i,j) := by
  simp [fetch,show i ≠ d by omega,show i ≠ k by omega]

theorem place_bound (i j : ℕ) (e : d+1 ≤ i) :
    place c k n d l (i,j) = (i,j) := by
  simp [place,target,show i ≠ d by omega,show ¬ i < d by omega]

theorem fetch_cut (a : j < l) : fetch k n d l (i,j) = (i,j) := by
  simp [fetch,not_le.mpr a,not_le.mpr ((right_le j).trans_lt a)]

theorem place_cut (a : j < l) : place c k n d l (i,j) = (i,j) := by
  simp [place,target,not_le.mpr a,not_le.mpr ((right_le j).trans_lt a)]

theorem fetch_fixed (kd : k < d) (kc : alphabet k ∉ c) (dc : alphabet d ∉ c)
    (a : protectedAt c k n i j) : fetch k n d l (i,j) = (i,j) := by
  rcases a with e|⟨rfl,e⟩
  · simp [fetch,show i ≠ k from fun h => kc (h ▸ e),show i ≠ d from fun h => dc (h ▸ e)]
  · simp [fetch,kd.ne,e.ne]

theorem place_fixed (kd : k < d) (dc : alphabet d ∉ c)
    (a : protectedAt c k n i j) : place c k n d l (i,j) = (i,j) := by
  have id : i ≠ d := by
    rcases a with e|⟨rfl,_⟩
    · exact fun h => dc (h ▸ e)
    · exact kd.ne
  simp [place,target,id,a]

theorem packed (a : target c k n d l i j) :
    fetch k n d l (place c k n d l (i,j)) = (k,Nat.pair n (Nat.pair i j)) := by
  have e := a.2.1.trans (Nat.right_le_pair i j)
  simp [place,a.1.ne,a,fetch,e]

end Idempotent_Ultrafilters.Universe.Feferman.Pack
