module

public import Idempotent_Ultrafilters.ProgramCourseStd
public import Idempotent_Ultrafilters.ProgramTerms

/-! # Programs for constructing arithmetic terms, with standard interpretations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode

open Internal

def tvar : PRCode 1 := pair.at2 .zero (.get 0)
def tzero : PRCode 0 := pair.at2 one .zero
def tsucc : PRCode 1 := pair.at2 (num 2) (.get 0)
def tadd : PRCode 2 := pair.at2 (num 3) pair
def tmul : PRCode 2 := pair.at2 (num 4) pair

namespace Model

variable {A : Type} (M : Model A)

def tvar := M.unary PRCode.tvar
def tzero := M.run PRCode.tzero Fin.elim0
def tsucc := M.unary PRCode.tsucc
def tadd := M.binary PRCode.tadd
def tmul := M.binary PRCode.tmul

theorem tvar_eq (i : A) : M.tvar i = M.pair M.zero i := by
  unfold tvar unary PRCode.tvar
  rw [M.run_at2,M.run_zero,M.run_get]; rfl

theorem tzero_eq : M.tzero = M.pair M.one M.zero := by
  unfold tzero PRCode.tzero
  rw [M.run_at2,M.run_one,M.run_zero]; rfl

theorem tsucc_eq (i : A) : M.tsucc i = M.pair (M.num 2) i := by
  unfold tsucc unary PRCode.tsucc
  rw [M.run_at2,M.run_num,M.run_get]; rfl

theorem tadd_eq (i j : A) : M.tadd i j = M.pair (M.num 3) (M.pair i j) := by
  unfold tadd binary PRCode.tadd
  rw [M.run_at2,M.run_num]; rfl

theorem tmul_eq (i j : A) : M.tmul i j = M.pair (M.num 4) (M.pair i j) := by
  unfold tmul binary PRCode.tmul
  rw [M.run_at2,M.run_num]; rfl

namespace Arithmetic

variable {M} (h : M.Arithmetic)
include h

theorem tzero_num : M.tzero = M.num SatLang.zero := by
  rw [M.tzero_eq,h.pair_ge (h.zero_le _),one,M.plus_zero,M.times_succ,M.times_zero,h.zero_plus,
    M.plus_succ,M.plus_zero]
  rfl

theorem tv_num_zero (s : A) : M.tv s (M.num SatLang.zero) = M.zero := by
  rw [← h.tzero_num,M.tzero_eq,h.tv_zero]

end Arithmetic
end Model

theorem std_tvar (i : ℕ) : standard.tvar i = SatLang.var i := by
  rw [standard.tvar_eq,std_pair]; rfl

theorem std_tzero : standard.tzero = SatLang.zero := by
  rw [standard.tzero_eq,std_pair]; rfl

theorem std_tsucc (i : ℕ) : standard.tsucc i = SatLang.succ i := by
  rw [standard.tsucc_eq,std_pair,std_num]; rfl

theorem std_tadd (i j : ℕ) : standard.tadd i j = SatLang.add i j := by
  rw [standard.tadd_eq,std_pair,std_pair,std_num]; rfl

theorem std_tmul (i j : ℕ) : standard.tmul i j = SatLang.mul i j := by
  rw [standard.tmul_eq,std_pair,std_pair,std_num]; rfl

theorem std_tv (s i : ℕ) : standard.tv s i = SatLang.termVal s i := by
  refine std_course evalOp (g := SatLang.evalOp) ?_ s i
  intro x t a
  rw [standard_arithmetic.evalOp_eq]
  simp only [std_left,std_right,std_zero,std_num,std_encode_entry,std_entry x,std_succ,
    std_plus,std_times,SatLang.evalOp]

end Idempotent_Ultrafilters.Higher.PRCode
