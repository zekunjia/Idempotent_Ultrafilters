module

public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Primitive recursive encoders for finite sequences

Gödel's remainder function reads a coded sequence through an arithmetic
operation. To make the choice of a code primitive recursive, we bound
the search by a common multiple of all the moduli. A Chinese remainder
solution can be reduced modulo that multiple without changing any entry.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Beta

def get (n i : ℕ) : ℕ := Nat.beta n i

theorem get_pr : Primrec₂ get :=
  (Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))).to₂

private theorem factorial_pr : Primrec Nat.factorial := by
  have h : Primrec₂ fun i x : ℕ => (i + 1) * x :=
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  apply (Primrec.nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ]
    exact congrArg ((n + 1) * ·) ih

private def bound (f : ℕ → ℕ → ℕ) (a : ℕ) : ℕ → ℕ :=
  Nat.rec (f a 0) (fun i x => x + f a (i + 1) + 1)

private theorem bound_pr {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) : Primrec₂ (bound f) :=
  Primrec.nat_rec (g := fun a u => u.2 + f a (u.1 + 1) + 1)
    (h.comp Primrec.id (Primrec.const 0))
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (h.comp Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))).to₂

private theorem bound_spec (f : ℕ → ℕ → ℕ) (a n : ℕ) :
    n ≤ bound f a n ∧ ∀ i ≤ n, f a i ≤ bound f a n := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, fun i h => by rw [Nat.eq_zero_of_le_zero h]; exact le_rfl⟩
  | succ n ih =>
    change n + 1 ≤ bound f a n + f a (n + 1) + 1 ∧
      ∀ i ≤ n + 1, f a i ≤ bound f a n + f a (n + 1) + 1
    refine ⟨by omega, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | d
    · omega
    · have := ih.2 i (Nat.le_of_lt_succ d)
      omega

private theorem feasible (a : ℕ → ℕ) (n b : ℕ)
    (hn : n ≤ b) (hb : ∀ i ≤ n, a i ≤ b) :
    ∃ w ≤ Nat.factorial ((n + 1) * b.factorial + 1),
      ∀ i ≤ n, get (Nat.pair w b.factorial) i = a i := by
  let m := fun i : ℕ => (i+1) * b.factorial + 1
  have cop (i j : ℕ) (ij : i < j) (hj : j ≤ n) : Nat.Coprime (m i) (m j) :=
    Nat.coprime_mul_succ (Nat.dvd_factorial (by omega) (by omega))
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset a m (Finset.range (n+1))
    (fun _ _ => Nat.succ_ne_zero _) (by
      intro i hi j hj ne
      rcases lt_or_gt_of_ne ne with l|l
      · exact cop _ _ l (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · exact (cop _ _ l (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).symm)
  refine ⟨x % (m n).factorial, (Nat.mod_lt _ (Nat.factorial_pos _)).le, ?_⟩
  intro i hi
  have div : m i ∣ (m n).factorial :=
    Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)))
  have small : a i < m i := Nat.lt_succ_of_le
    (((hb i hi).trans (Nat.self_le_factorial _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)))
  simp only [get, Nat.beta, Nat.unpair_pair]
  exact (Nat.mod_mod_of_dvd x div).trans (Nat.mod_eq_of_modEq
    (hx i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) small)

theorem sequence {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    ∃ g : ℕ → ℕ → ℕ, Primrec₂ g ∧ ∀ a n i, i ≤ n → get (g a n) i = f a i := by
  let b : ℕ × ℕ → ℕ := fun p => (bound f p.1 p.2).factorial
  let cap : ℕ × ℕ → ℕ := fun p => Nat.factorial ((p.2 + 1) * b p + 1)
  let ok (p : ℕ × ℕ) (w : ℕ) :=
    (List.range (p.2 + 1)).all (fun i => get (Nat.pair w (b p)) i == f p.1 i) = true
  have pb : Primrec b := factorial_pr.comp ((bound_pr h).comp Primrec.fst Primrec.snd)
  have pc : Primrec cap := factorial_pr.comp (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) pb))
  have po : PrimrecRel ok := by
    have test : Primrec₂ fun (pw : (ℕ × ℕ) × ℕ) (i : ℕ) =>
        get (Nat.pair pw.2 (b pw.1)) i == f pw.1.1 i :=
      (Primrec.beq.comp
        (get_pr.comp (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst)
          (pb.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)
        (h.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
    exact Primrec.eq.comp
      (Primrec.list_all (Primrec.list_range.comp
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))) test) (Primrec.const true)
  let : DecidableRel ok := fun p w => by unfold ok; infer_instance
  let code := fun p => Nat.pair (Nat.findGreatest (ok p) (cap p)) (b p)
  have pcode : Primrec code :=
    Primrec₂.natPair.comp (Primrec.nat_findGreatest pc po) pb
  refine ⟨fun a n => code (a,n), pcode.to₂, ?_⟩
  intro a n i hi
  obtain ⟨hn, hb⟩ := bound_spec f a n
  obtain ⟨v, hv, ve⟩ := feasible (f a) n _ hn hb
  have spec (w : ℕ) : ok (a,n) w ↔ ∀ j ≤ n, get (Nat.pair w (b (a,n))) j = f a j := by
    simp [ok, Nat.lt_succ_iff]
  exact (spec _).mp (Nat.findGreatest_spec (P := ok (a,n)) hv ((spec _).mpr ve)) i hi

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Beta
