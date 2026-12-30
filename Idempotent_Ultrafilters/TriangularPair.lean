module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring

/-! # Diagonal enumeration of pairs and effective change of addresses -/

@[expose] public section

namespace Idempotent_Ultrafilters.Triangular

def start (n : ℕ) := n * (n + 1) / 2
def pair (m j : ℕ) := start (m+j) + j
def level (z : ℕ) := Nat.findGreatest (fun n => start n ≤ z) z

def unpair (z : ℕ) : ℕ × ℕ :=
  let k := level z
  let j := z - start k
  (k - j, j)

@[simp] theorem start_zero : start 0 = 0 := rfl

theorem step (n : ℕ) : start (n+1) = start n + n + 1 := by
  unfold start
  rw [show (n+1)*(n+1+1) = n*(n+1) + (n+1)*2 from by ring]
  omega

theorem lower (n : ℕ) : n ≤ start n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n _ => rw [step]; omega

theorem left_le (m j : ℕ) : m ≤ pair m j := by
  unfold pair
  have := lower (m+j)
  omega

theorem right_le (m j : ℕ) : j ≤ pair m j := Nat.le_add_left _ _

theorem bounds (z : ℕ) : start (level z) ≤ z ∧ z < start (level z + 1) := by
  refine ⟨Nat.findGreatest_spec (P := fun n => start n ≤ z)
    (Nat.zero_le _) (by simp),?_⟩
  by_contra! h
  have g : level z + 1 ≤ level z :=
    Nat.le_findGreatest (P := fun n => start n ≤ z) ((lower _).trans h) h
  omega

@[simp] theorem level_pair (m j : ℕ) : level (pair m j) = m+j := by
  have a : StrictMono start := strictMono_nat_of_lt_succ fun n => by rw [step]; omega
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(lower _).trans (Nat.le_add_right _ _),fun _ => Nat.le_add_right _ _,?_⟩
  intro n lt _ h
  have b := (a.monotone (show m+j+1 ≤ n from lt)).trans h
  rw [step,pair] at b
  omega

@[simp] theorem unpair_pair (m j : ℕ) : unpair (pair m j) = (m,j) := by
  unfold unpair
  rw [level_pair]
  simp [pair]

@[simp] theorem pair_unpair (z : ℕ) : pair (unpair z).1 (unpair z).2 = z := by
  obtain ⟨lo,hi⟩ := bounds z
  rw [step] at hi
  have u : z - start (level z) ≤ level z := by omega
  simp only [pair,unpair,Nat.sub_add_cancel u,Nat.add_sub_of_le lo]

def coding : ℕ × ℕ ≃ ℕ :=
  ⟨fun z => pair z.1 z.2,unpair,fun z => unpair_pair z.1 z.2,pair_unpair⟩

theorem start_pr : Primrec start :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id Primrec.succ) (Primrec.const 2)

theorem pair_pr : Primrec₂ pair :=
  Primrec.nat_add.comp (start_pr.comp Primrec.nat_add) Primrec.snd

theorem level_pr : Primrec level :=
  Primrec.nat_findGreatest (p := fun z n => start n ≤ z) Primrec.id
    (Primrec.nat_le.comp (start_pr.comp Primrec.snd) Primrec.fst)

theorem unpair_pr : Primrec unpair := by
  have j := Primrec.nat_sub.comp Primrec.id (start_pr.comp level_pr)
  exact (Primrec.nat_sub.comp level_pr j).pair j

def recode : ℕ ≃ ℕ := Nat.pairEquiv.symm.trans coding

theorem recode_pr : Primrec recode :=
  pair_pr.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

theorem decode_pr : Primrec recode.symm :=
  Primrec₂.natPair.comp (Primrec.fst.comp unpair_pr) (Primrec.snd.comp unpair_pr)

@[simp] theorem recode_pair (m j : ℕ) : recode (Nat.pair m j) = pair m j := by
  change pair (Nat.unpair _).1 (Nat.unpair _).2 = _
  rw [Nat.unpair_pair]

@[simp] theorem decode_pair (m j : ℕ) : recode.symm (pair m j) = Nat.pair m j := by
  rw [← recode_pair,recode.symm_apply_apply]

end Idempotent_Ultrafilters.Triangular
