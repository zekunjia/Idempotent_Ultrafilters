module

public import Idempotent_Ultrafilters.KleeneConverse
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.IntervalCases

/-!
# An effective numbering for Kleene programs

Reserve 0 and 1 for the nullary constructors. Every other index has the
form 2 + 6m + t, with t < 6. The payload m is either a numerical argument,
one subprogram index, or a pair of subprogram indices. Each recursive
call of the decoder goes to a strictly smaller number.

The same numbering is used at the top level and at every universal
application. Independence of the decoder below concerns existence of a
reduction, not invariance of the execution of a fixed program.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Kleene

open Filter Selective

namespace Code

/-- An instruction with a payload. The six tags are, in order, constant,
projection, composition, recursion, function application and type-2 query. -/
def block (t m : ℕ) := 6 * m + t + 2

def number : Code → ℕ
  | .succ => 0
  | .univ => 1
  | .const q => block 0 q
  | .proj i => block 1 i
  | .comp g f => block 2 (Nat.pair (number g) (number f))
  | .prec f g => block 3 (Nat.pair (number f) (number g))
  | .oracle i => block 4 i
  | .query c => block 5 (number c)

/-- A total executable decoder with no unused indices. -/
def ofIndex : ℕ → Code
  | 0 => .succ
  | 1 => .univ
  | n + 2 =>
    match n % 6 with
    | 0 => .const (n / 6)
    | 1 => .proj (n / 6)
    | 2 => .comp (ofIndex (n / 6).unpair.1) (ofIndex (n / 6).unpair.2)
    | 3 => .prec (ofIndex (n / 6).unpair.1) (ofIndex (n / 6).unpair.2)
    | 4 => .oracle (n / 6)
    | _ => .query (ofIndex (n / 6))
termination_by n => n
decreasing_by
  all_goals
    have l := Nat.unpair_left_le (n / 6)
    have r := Nat.unpair_right_le (n / 6)
    omega

private theorem ofIndex_block (t m : ℕ) (ht : t < 6) :
    ofIndex (block t m) =
      match (generalizing := false) t with
      | 0 => .const m
      | 1 => .proj m
      | 2 => .comp (ofIndex m.unpair.1) (ofIndex m.unpair.2)
      | 3 => .prec (ofIndex m.unpair.1) (ofIndex m.unpair.2)
      | 4 => .oracle m
      | _ => .query (ofIndex m) := by
  rw [block, ofIndex, show (6 * m + t) % 6 = t by omega, show (6 * m + t) / 6 = m by omega]

@[simp] theorem ofIndex_number (c : Code) : ofIndex (number c) = c := by
  induction c with
  | succ | univ => rw [number, ofIndex]
  | const | proj | oracle => rw [number, ofIndex_block _ _ (by decide)]; rfl
  | comp _ _ i j | prec _ _ i j =>
    rw [number, ofIndex_block _ _ (by decide)]
    simp only [Nat.unpair_pair, i, j]
  | query _ i =>
    rw [number, ofIndex_block _ _ (by decide)]
    simp only [i]

@[simp] theorem number_ofIndex (n : ℕ) : number (ofIndex n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => rw [ofIndex, number]
    | m + 2 =>
      have hm : m / 6 < m + 2 := by omega
      have hl := (Nat.unpair_left_le _).trans_lt hm
      have hr := (Nat.unpair_right_le _).trans_lt hm
      rw [ofIndex]
      have h := Nat.mod_lt m (by decide : 0 < 6)
      generalize ht : m % 6 = t at h ⊢
      interval_cases t <;>
        simp only [number, ih _ hl, ih _ hr, ih _ hm, Nat.pair_unpair, block] <;> omega

theorem ofIndex_surjective : Function.Surjective ofIndex := fun c => ⟨_, ofIndex_number c⟩

def numbering : Code ≃ ℕ := ⟨number, ofIndex, ofIndex_number, number_ofIndex⟩

instance : Denumerable Code := Denumerable.mk' numbering

theorem number_pr : Primrec number := Primrec.encode

theorem ofIndex_pr : Primrec ofIndex := Primrec.ofNat Code

/-- Tags 6 and 7 distinguish successor and universal application. -/
def tag (n : ℕ) := if n < 2 then n + 6 else (n - 2) % 6

def payload (n : ℕ) := (n - 2) / 6

theorem block_pr : Primrec₂ block :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd) Primrec.fst) (Primrec.const 2)).to₂

theorem const_pr : Primrec const :=
  Primrec.encode_iff.mp (block_pr.comp (Primrec.const 0) Primrec.id)

theorem proj_pr : Primrec proj :=
  Primrec.encode_iff.mp (block_pr.comp (Primrec.const 1) Primrec.id)

theorem comp_pr : Primrec₂ comp :=
  Primrec₂.encode_iff.mp (block_pr.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (number_pr.comp Primrec.fst) (number_pr.comp Primrec.snd))).to₂

theorem prec_pr : Primrec₂ prec :=
  Primrec₂.encode_iff.mp (block_pr.comp (Primrec.const 3)
    (Primrec₂.natPair.comp (number_pr.comp Primrec.fst) (number_pr.comp Primrec.snd))).to₂

theorem oracle_pr : Primrec oracle :=
  Primrec.encode_iff.mp (block_pr.comp (Primrec.const 4) Primrec.id)

theorem query_pr : Primrec query :=
  Primrec.encode_iff.mp (block_pr.comp (Primrec.const 5) number_pr)

theorem tag_pr : Primrec tag :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp Primrec.id (Primrec.const 6))
    (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)) (Primrec.const 6))

theorem payload_pr : Primrec payload :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)) (Primrec.const 6)

theorem first_pr : Primrec (fun n => (payload n).unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp payload_pr)

theorem second_pr : Primrec (fun n => (payload n).unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp payload_pr)

theorem tag_block (t m : ℕ) (ht : t < 6) : tag (block t m) = t := by
  unfold tag block
  split <;> omega

theorem payload_block (t m : ℕ) (ht : t < 6) : payload (block t m) = m := by
  unfold payload block
  omega

end Code

variable {u v : Ultrafilter ℕ} {D E : ℕ → Code}

/-- One numeric program index and one fixed real parameter work on every
input. The universal instruction and the outer program use the same
explicit decoder. -/
def IndexedReducible (v u : Ultrafilter ℕ) : Prop :=
  ∃ (e : ℕ) (x : ℕ → ℕ), ∀ a,
    Eval Code.ofIndex (obj u) (args a x) (Code.ofIndex e) [] (obj v a)

theorem indexed_iff_reducible :
    IndexedReducible v u ↔ Reducible Code.ofIndex v u := by
  constructor
  · rintro ⟨e, x, eval⟩
    exact ⟨Code.ofIndex e, x, eval⟩
  · rintro ⟨c, x, eval⟩
    exact ⟨c.number, x, by simpa only [Code.ofIndex_number] using eval⟩

/-- Equivalently, call the universal instruction with just that index. -/
theorem indexed_iff_universal :
    IndexedReducible v u ↔ ∃ (e : ℕ) (x : ℕ → ℕ), ∀ a,
      Eval Code.ofIndex (obj u) (args a x) .univ [e] (obj v a) := by
  constructor
  · rintro ⟨e, x, ev⟩
    exact ⟨e, x, fun a => .univ _ _ _ (ev a)⟩
  · rintro ⟨e, x, ev⟩
    refine ⟨e, x, fun a => ?_⟩
    cases ev a with
    | univ _ _ _ d => exact d

theorem indexed_iff_generated (hu : IsSelective u) (hv : Free v) :
    IndexedReducible v u ↔ Generated u v :=
  indexed_iff_reducible.trans (reducible_iff_generated Code.ofIndex_surjective hu hv)

theorem indexed_iff_closure (hu : IsSelective u) (hv : Free v) :
    IndexedReducible v u ↔ Closure u v :=
  indexed_iff_reducible.trans (reducible_iff_closure Code.ofIndex_surjective hu hv)

theorem IndexedReducible.not_idempotent (h : IndexedReducible v u)
    (hu : IsSelective u) (hv : Free v) : ¬ Idempotent v :=
  (generated hu hv (indexed_iff_reducible.mp h)).2

/-- This assertion is about the reducibility relation on a selective
oracle and a free target. No translator between arbitrary decoders is
assumed to be computable. -/
theorem reducible_decoder_iff (hd : Function.Surjective D) (he : Function.Surjective E)
    (hu : IsSelective u) (hv : Free v) : Reducible D v u ↔ Reducible E v u :=
  (reducible_iff_generated hd hu hv).trans (reducible_iff_generated he hu hv).symm

theorem indexed_iff_decoder (hd : Function.Surjective D) (hu : IsSelective u) (hv : Free v) :
    IndexedReducible v u ↔ Reducible D v u :=
  indexed_iff_reducible.trans (reducible_decoder_iff Code.ofIndex_surjective hd hu hv)

end Idempotent_Ultrafilters.Kleene
