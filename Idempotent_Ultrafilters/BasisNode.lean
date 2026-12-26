module

public import Idempotent_Ultrafilters.BasisSearch
public import Idempotent_Ultrafilters.BasisCode

/-! # A tree searching for a simultaneous additive refinement

The witness stores a point in every row, a positive translation index
for every included point, and a refinement index for each old row.
Zero in the translation column denotes absence of a point.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BasisNode

open Bases

def pos (i : ℕ) := cell 0 i
def slot (i a : ℕ) := cell 1 (cell i a)
def ref (t i : ℕ) := cell 2 (cell t i)

def Seen (n : ℕ) (s : ℕ → ℕ) (i a : ℕ) := slot i a < n ∧ s (slot i a) ≠ 0
def Must (n : ℕ) (s : ℕ → ℕ) (i a : ℕ) := slot i a < n → s (slot i a) ≠ 0

def Check (A T : Set ℕ) (n : ℕ) (s : ℕ → ℕ) :=
  (∀ i, pos i < n → Must n s i (s (pos i))) ∧
  (∀ i, ¬ Seen n s i 0) ∧
  (∀ i j a, i ≤ j → Seen n s j a → Must n s i a) ∧
  (∀ i a b, Seen n s i a → Seen n s (s (slot i a)) b → Must n s i (a+b)) ∧
  (∀ a b, Seen n s 0 a → Seen n s 0 b → (a ∈ A ↔ b ∈ A)) ∧
  (∀ t i a, ref t i < n → Seen n s (s (ref t i)) a → a ∈ row (row T t) i)

variable {A T : Set ℕ} {n m : ℕ} {s u : ℕ → ℕ}

theorem weaken (c : Check A T m u) (le : n ≤ m) (e : ∀ i < n, s i = u i) :
    Check A T n s := by
  have see {i a} (p : Seen n s i a) : Seen m u i a :=
    ⟨p.1.trans_le le,by rw [← e _ p.1]; exact p.2⟩
  have req {i a} (p : Must m u i a) : Must n s i a := by
    intro h
    rw [e _ h]
    exact p (h.trans_le le)
  obtain ⟨pick,nz,mono,add,dec,below⟩ := c
  refine ⟨?_,fun i p => nz i (see p),fun i j a ij p => req (mono i j a ij (see p)),
    ?_,fun a b pa pb => dec a b (see pa) (see pb),?_⟩
  · intro i hi
    rw [e _ hi]
    exact req (pick i (hi.trans_le le))
  · intro i a b pa pb
    rw [e _ pa.1] at pb
    exact req (add i a b (see pa) (see pb))
  · intro t i a hi p
    rw [e _ hi] at p
    exact below t i a (hi.trans_le le) (see p)

theorem local_check (A T : Set ℕ) (n : ℕ) (s u : ℕ → ℕ) (e : ∀ i < n, s i = u i) :
    Check A T n s ↔ Check A T n u :=
  ⟨fun p => weaken p le_rfl fun i hi => (e i hi).symm,fun p => weaken p le_rfl e⟩

def bits (s : ℕ → ℕ) : Set ℕ := {j | s (cell 1 j) ≠ 0}

private theorem exists_gt_max (a b : ℕ) : ∃ m, a < m ∧ b < m :=
  ⟨_,max_lt_iff.mp (Nat.lt_succ_self (max a b))⟩

theorem result (d : ∀ n, Check A T n s) :
    Basis (bits s) ∧ Decides (bits s) A ∧ ∀ t, Below (bits s) (row T t) := by
  have point (i : ℕ) : s (pos i) ∈ row (bits s) i := by
    obtain ⟨m,hm,hg⟩ := exists_gt_max (pos i) (slot i (s (pos i)))
    exact (d m).1 _ hm hg
  have dec (a b : ℕ) (ha : a ∈ row (bits s) 0) (hb : b ∈ row (bits s) 0) :
      a ∈ A ↔ b ∈ A := by
    obtain ⟨m,hm,hg⟩ := exists_gt_max (slot 0 a) (slot 0 b)
    exact (d m).2.2.2.2.1 a b ⟨hm,ha⟩ ⟨hg,hb⟩
  refine ⟨⟨fun i => ⟨_,point i⟩,?_,?_,?_⟩,?_,?_⟩
  · intro i p
    exact (d (slot i 0 + 1)).2.1 i ⟨Nat.lt_succ_self _,p⟩
  · intro i j h a p
    obtain ⟨m,hm,hg⟩ := exists_gt_max (slot j a) (slot i a)
    exact (d m).2.2.1 i j a (le_of_not_gt h) ⟨hm,p⟩ hg
  · intro i a p
    refine ⟨s (slot i a),fun b q => ?_⟩
    obtain ⟨m,hm,hg⟩ := exists_gt_max (max (slot i a) (slot (s (slot i a)) b)) (slot i (a+b))
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hm
    exact (d m).2.2.2.1 i a b ⟨ha,p⟩ ⟨hb,q⟩ hg
  · by_cases e : s (pos 0) ∈ A
    · exact Or.inl fun a p => (dec _ _ p (point 0)).mpr e
    · exact Or.inr fun a p h => e ((dec _ _ p (point 0)).mp h)
  · intro t i
    refine ⟨s (ref t i),fun a p => ?_⟩
    obtain ⟨m,hm,hg⟩ := exists_gt_max (ref t i) (slot (s (ref t i)) a)
    exact (d m).2.2.2.2.2 t i a hm ⟨hg,p⟩

private noncomputable def grid (f : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  Function.extend (fun x : ℕ × ℕ => cell x.1 x.2) (Function.uncurry f) (fun _ => 0)

private theorem grid_get (f : ℕ → ℕ → ℕ) (i j : ℕ) : grid f (cell i j) = f i j := by
  have inj : Function.Injective (fun x : ℕ × ℕ => cell x.1 x.2) :=
    fun _ _ e => Prod.ext (cell_injective e).1 (cell_injective e).2
  exact inj.extend_apply _ _ (i,j)

theorem witness {S : Set ℕ} (hb : Basis S) (hd : Decides S A)
    (he : ∀ t, Below S (row T t)) : ∃ s, ∀ n, Check A T n s := by
  classical
  choose p hp using hb.1
  have step (i a : ℕ) : ∃ j : ℕ, a ∈ row S i → ∀ b ∈ row S j, a + b ∈ row S i := by
    by_cases e : a ∈ row S i
    · obtain ⟨j,hj⟩ := hb.2.2.2 i a e
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun m => (e m).elim⟩
  choose u hu using step
  choose f hf using (show ∀ t i, ∃ j, ∀ a, a ∈ row S j → a ∈ row (row T t) i from he)
  let f₁ := fun i a => if a ∈ row S i then u i a + 1 else 0
  let s := grid (fun i => if i = 0 then p else if i = 1 then grid f₁ else grid f)
  have bit (i a) : s (slot i a) = f₁ i a := by simp [s,slot,grid_get]
  have seen {i a n} (e : Seen n s i a) : a ∈ row S i := by
    by_contra hn
    exact e.2 (by simp [bit,f₁,hn])
  have must {i a n} (e : a ∈ row S i) : Must n s i a :=
    fun _ => by simp [bit,f₁,e]
  refine ⟨s,fun n => ⟨?_,fun i e => hb.2.1 i (seen e),
    fun _ _ _ le e => must (hb.mono le (seen e)),?_,?_,?_⟩⟩
  · intro i _
    apply must
    simpa only [pos,s,grid_get,ite_true] using hp i
  · intro i a b e z
    apply must
    apply hu i a (seen e) b
    have ez := seen z
    rw [bit,show f₁ i a = u i a + 1 from ite_eq_left (seen e)] at ez
    exact hb.mono (Nat.le_succ _) ez
  · intro a b e r
    rcases hd with yes|no
    · exact iff_of_true (yes _ (seen e)) (yes _ (seen r))
    · exact iff_of_false (no _ (seen e)) (no _ (seen r))
  · intro t i a _ e
    apply hf t i a
    simpa [s,ref,grid_get] using seen e

end Idempotent_Ultrafilters.Universe.BasisNode
