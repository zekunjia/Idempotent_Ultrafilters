module

public import Idempotent_Ultrafilters.LeastBasis
public import Idempotent_Ultrafilters.PlainLanguage

/-!
# Definable short well-orders yield parameter-free idempotents

The only definability hypothesis concerns a strict ordering of two sets.
The formula for membership quantifies over two tables of countable
records, tests completeness and leastness, and inspects the final decision.
It uses no extra real, no numerical parameter, and no family predicate.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Bases

open Mixed Mixed.PlainRelation

variable {n r : ℕ} {R : OrderRel}

private theorem row_mem {P Q : Tuple n r → ℕ} (a : Numeric P) (b : Numeric Q)
    (S : Fin r) :
    PlainRelation fun v => Q v ∈ row (v.2 S) (P v) :=
  (((a.add b).mul (a.add b)).add a).mem S

private theorem row_eq (i : Fin n) (S T : Fin r) :
    PlainRelation fun v : Tuple n r => row (v.2 S) (v.1 i) = v.2 T := by
  have hp : PlainRelation (fun v : Tuple n r =>
      ∀ j, j ∈ row (v.2 S) (v.1 i) ↔ j ∈ v.2 T) := by
    apply allNat
    exact (row_mem (Numeric.var i.succ) (Numeric.var 0) S).iff ((Numeric.var 0).mem T)
  exact hp.congr fun _ => Set.ext_iff

theorem basis_plain (S : Fin r) :
    PlainRelation fun v : Tuple n r => Basis (v.2 S) := by
  unfold Basis
  apply conj
  · apply allNat
    apply exNat
    exact row_mem (Numeric.var 1) (Numeric.var 0) S
  apply conj
  · apply allNat
    exact (row_mem (Numeric.var 0) Numeric.zero S).neg
  apply conj
  · apply allNat
    apply allNat
    apply imp
    · exact ((Numeric.var 0).lt (Numeric.var 1)).neg
    apply allNat
    exact (row_mem (Numeric.var 1) (Numeric.var 0) S).imp
      (row_mem (Numeric.var 2) (Numeric.var 0) S)
  · apply allNat
    apply allNat
    apply imp
    · exact row_mem (Numeric.var 1) (Numeric.var 0) S
    apply exNat
    apply allNat
    exact (row_mem (Numeric.var 1) (Numeric.var 0) S).imp
      (row_mem (Numeric.var 3) ((Numeric.var 2).add (Numeric.var 0)) S)

theorem below_plain (S T : Fin r) :
    PlainRelation fun v : Tuple n r => Below (v.2 S) (v.2 T) := by
  unfold Below
  apply allNat
  apply exNat
  apply allNat
  exact (row_mem (Numeric.var 1) (Numeric.var 0) S).imp
    (row_mem (Numeric.var 2) (Numeric.var 0) T)

theorem positive_plain (S A : Fin r) :
    PlainRelation fun v : Tuple n r => Positive (v.2 S) (v.2 A) := by
  unfold Positive
  apply allNat
  exact (row_mem Numeric.zero (Numeric.var 0) S).imp ((Numeric.var 0).mem A)

theorem decides_plain (S A : Fin r) :
    PlainRelation fun v : Tuple n r => Decides (v.2 S) (v.2 A) := by
  unfold Decides
  apply disj (positive_plain S A)
  apply allNat
  exact (row_mem Numeric.zero (Numeric.var 0) S).imp ((Numeric.var 0).mem A).neg

theorem entry_plain (d t X S : Fin r) :
    PlainRelation fun v : Tuple n r => Entry (v.2 d) (v.2 t) (v.2 X) (v.2 S) := by
  unfold Entry
  apply exNat
  exact (row_eq 0 d X).conj (row_eq 0 t S)

theorem covers_plain (hr : PlainOrder R) (d t A : Fin r) :
    PlainRelation fun v : Tuple n r => Covers R (v.2 d) (v.2 t) (v.2 A) := by
  unfold Covers
  apply allSet
  apply PlainRelation.iff
  · exact (hr.apply 0 A.succ).disj (same 0 A.succ)
  apply exSet
  exact entry_plain d.succ.succ t.succ.succ 1 0

theorem checks_plain (hr : PlainOrder R) (d t X S : Fin r) :
    PlainRelation fun v : Tuple n r => Checks R (v.2 d) (v.2 t) (v.2 X) (v.2 S) := by
  unfold Checks
  apply conj (basis_plain S)
  apply conj (decides_plain S X)
  apply allSet
  apply allSet
  exact (entry_plain d.succ.succ t.succ.succ 1 0).imp
    ((hr.apply 1 X.succ.succ).imp (below_plain S.succ.succ 0))

theorem record_plain (hr : PlainOrder R) (d t A : Fin r) :
    PlainRelation fun v : Tuple n r => Record R (v.2 d) (v.2 t) (v.2 A) := by
  unfold Record
  apply conj (covers_plain hr d t A)
  apply allSet
  apply allSet
  apply imp (entry_plain d.succ.succ t.succ.succ 1 0)
  apply conj (checks_plain hr d.succ.succ t.succ.succ 1 0)
  apply allSet
  exact (checks_plain hr d.succ.succ.succ t.succ.succ.succ 2 0).imp (hr.apply 0 1).neg

theorem accepted_plain (hr : PlainOrder R) (A : Fin r) :
    PlainRelation fun v : Tuple n r => Accepted R (v.2 A) := by
  unfold Accepted
  apply exSet
  apply exSet
  apply conj (record_plain hr 1 0 A.succ.succ)
  apply exSet
  exact (entry_plain 2 1 A.succ.succ.succ 0).conj (positive_plain 0 A.succ.succ.succ)

/-- A finite formula with only an input set slot expresses acceptance. -/
theorem accepted_parameterFree (hr : PlainOrder R) :
    ParameterFree {A | Accepted R A} := by
  obtain ⟨φ, hp, he⟩ := accepted_plain (n := 0) (r := 1) hr 0
  exact ⟨φ, hp, Set.ext fun A => he (Fin.elim0, push A Fin.elim0)⟩

/-- A parameter-free two-sorted definition of a short well-order suffices
for a parameter-free definition of a free idempotent. -/
theorem Short.definable_idempotent (h : Short R) (hr : PlainOrder R) :
    ∃ U : Ultrafilter ℕ, Free U ∧ Idempotent U ∧ ParameterFree (members U) := by
  obtain ⟨U, hf, hi, hu⟩ := h.idempotent
  refine ⟨U, hf, hi, ?_⟩
  rw [show members U = {A | Accepted R A} from Set.ext hu]
  exact accepted_parameterFree hr

/-- No free ultrafilter can exclude every free idempotent definable with
number and set parameters and with that ultrafilter as predicate. -/
theorem Short.no_witness (h : Short R) (hr : PlainOrder R) :
    ¬ ∃ U : Ultrafilter ℕ, Free U ∧ AvoidsMixed U := by
  obtain ⟨_, hf, hi, hd⟩ := h.definable_idempotent hr
  exact Mixed.no_witness hf hi hd

end Idempotent_Ultrafilters.Bases
