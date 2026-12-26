module

public import Idempotent_Ultrafilters.SelectiveLimit
public import Idempotent_Ultrafilters.Binary

/-!
# Iterated selective limits do not yield free idempotents

We use two nested inductions instead of assigning ordinal ranks.
Fix a hypothetical free idempotent q. In the closure of the principal
ultrafilters, no target can have the form u + q with u in the closure.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter
open scoped Classical

inductive Generated (p : UF) : UF → Prop where
  | point (n : ℕ) : Generated p (pure n)
  | limit {r : UF} {f : ℕ → UF} (e : Limits p r f)
      (h : ∀ i, Generated p (f i)) : Generated p r

variable {p q u r : UF} {f : ℕ → UF}

theorem Generated.of_large (h : Limits p r f) (hf : {n | Generated p (f n)} ∈ p) :
    Generated p r := by
  let g i := if Generated p (f i) then f i else (pure 0 : UF)
  apply Generated.limit (f := g)
  · intro A
    rw [h]
    constructor
    · intro ha
      exact mem_of_superset (inter_mem hf ha) fun i hi => by
        change A ∈ g i
        rw [show g i = f i from ite_eq_left hi.1]
        exact hi.2
    · intro ha
      apply mem_of_superset (inter_mem hf ha)
      intro i hi
      change A ∈ f i
      rw [← show g i = f i from ite_eq_left hi.1]
      exact hi.2
  · intro i
    unfold g
    split
    · assumption
    · exact .point 0

theorem Generated.image (h : Generated p q) (t : ℕ → ℕ) : Generated p (q.map t) := by
  induction h with
  | point n => rw [Ultrafilter.map_pure]; exact .point _
  | @limit r f e _ ih =>
    exact .limit (f := fun i => (f i).map t) (fun A => e (t ⁻¹' A)) ih

def add (u q : UF) : UF := u.bind fun n => q.map (fun m => m+n)

theorem mem_add (A : Set ℕ) : A ∈ add u q ↔ {n | {m | m+n ∈ A} ∈ q} ∈ u := Iff.rfl

theorem Limits.add_right (h : Limits p r f) (q : UF) :
    Limits p (add r q) (fun i => add (f i) q) :=
  fun A => h {n | {m | m+n ∈ A} ∈ q}

theorem add_point (n : ℕ) (q : UF) : add (pure n) q = q.map (fun m => m+n) := by
  apply Ultrafilter.ext
  intro A
  rfl

theorem add_assoc (v u q : UF) : add (add v u) q = add v (add u q) := by
  apply Ultrafilter.ext
  intro A
  change {k | {n | {m | m+(n+k) ∈ A} ∈ q} ∈ u} ∈ v ↔
    {k | {n | {m | m+n+k ∈ A} ∈ q} ∈ u} ∈ v
  simp only [Nat.add_assoc]

theorem point_of_not_free (h : ¬ Free u) : ∃ n, u = pure n := by
  unfold Free at h
  push Not at h
  obtain ⟨n,hn⟩ := h
  refine ⟨n,Ultrafilter.coe_le_coe.mp ?_⟩
  intro A ha
  exact mem_of_superset hn (singleton_subset_iff.mpr ha)

theorem add_free (u : UF) (hq : Free q) : Free (add u q) := by
  intro n hn
  obtain ⟨i,hi⟩ := Ultrafilter.nonempty_of_mem ((mem_add _).mp hn)
  obtain ⟨m,hm,hm'⟩ := Ultrafilter.nonempty_of_mem (inter_mem hi (hq.tail (n+1)))
  change m+i = n at hm
  change n+1 ≤ m at hm'
  omega

theorem point_inj (hi : Idempotent q) {a b : ℕ}
    (e : add (pure a) q = add (pure b) q) : a = b := by
  let d := a+b+1
  have hm := hi.multiples (show 0 < d by unfold d; omega)
  have he : {k | k % d = a} ∈ add (pure a) q := by
    rw [add_point,Ultrafilter.mem_map]
    refine mem_of_superset hm fun m h => ?_
    change (m+a) % d = a
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show a < d by unfold d; omega)]
  rw [e,add_point,Ultrafilter.mem_map] at he
  obtain ⟨m,h,h'⟩ := Ultrafilter.nonempty_of_mem (inter_mem hm he)
  change (m+b) % d = a at h'
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (show b < d by unfold d; omega)] at h'
  exact h'.symm

private theorem no_free_source (hp : IsSelective p) (hi : Idempotent q)
    (hr : Limits p r f) (hne : ∀ i, ¬ ∃ w, Generated p w ∧ add w q = f i)
    (hg : Generated p u) : add u q = r → ¬ Free u := by
  induction hg with
  | point n =>
    intro _ hf
    exact hf n (Ultrafilter.mem_pure.mpr rfl)
  | @limit v g he hg ih =>
    intro hv hf
    let E := {i | add (g i) q = r}
    by_cases h : E ∈ p
    · obtain ⟨i,hi'⟩ := Ultrafilter.nonempty_of_mem h
      obtain ⟨n,hn⟩ := point_of_not_free (ih i hi')
      have eq : add (pure n) q = r := hn ▸ (show add (g i) q = r from hi')
      apply hf n
      apply (he _).mpr
      apply mem_of_superset h
      intro j hj
      obtain ⟨m,hm⟩ := point_of_not_free (ih j hj)
      have eq' : add (pure m) q = r := hm ▸ (show add (g j) q = r from hj)
      have em := point_inj hi (eq'.trans eq.symm)
      change {n} ∈ g j
      rw [hm,em]
      exact Ultrafilter.mem_pure.mpr rfl
    · have hlim : Limits p r (fun i => add (g i) q) := hv ▸ he.add_right q
      have ht : {i | f i ≠ r} ∈ p :=
        univ_mem' (fun i e => hne i ⟨v,.limit he hg,hv.trans e.symm⟩)
      obtain ⟨i,hi'⟩ := Ultrafilter.nonempty_of_mem
        (hlim.unique hr hp (Ultrafilter.compl_mem_iff_notMem.mpr h) ht)
      exact hne i ⟨g i,hg i,hi'⟩

private theorem no_target (hp : IsSelective p) (hq : Free q) (hi : Idempotent q)
    (hgen : Generated p q) (hr : Generated p r) : ¬ ∃ w, Generated p w ∧ add w q = r := by
  induction hr with
  | point n =>
    rintro ⟨w,_,hw⟩
    apply add_free w hq n
    rw [hw]
    exact Ultrafilter.mem_pure.mpr rfl
  | @limit r f he _ ih =>
    rintro ⟨w,hw,eq⟩
    have hn := no_free_source hp hi he ih hw eq
    obtain ⟨n,rfl⟩ := point_of_not_free hn
    have hg : Generated p (add (pure n) q) := by
      rw [add_point]
      exact hgen.image _
    have hq' : add q q = q := Ultrafilter.ext fun A => (hi A).symm
    have eq' : add (add (pure n) q) q = r := by rw [add_assoc,hq',eq]
    exact no_free_source hp hi he ih hg eq' (add_free _ hq)

/-- The closure of the principal ultrafilters under limits along one selective
ultrafilter contains no free additive idempotent. -/
theorem Generated.not_idempotent (hg : Generated p q) (hp : IsSelective p)
    (hq : Free q) : ¬ Idempotent q := by
  intro hi
  exact no_target hp hq hi hg hg ⟨q,hg,Ultrafilter.ext fun A => (hi A).symm⟩

end Idempotent_Ultrafilters.Selective
