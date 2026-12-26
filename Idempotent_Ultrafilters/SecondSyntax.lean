module

public import Idempotent_Ultrafilters.SecondMatrices

/-! # A two-sorted language with number equality and set membership -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

inductive Term where
  | var (i : ℕ)
  | zero
  | succ (p : Term)
  | un {f : ℕ → ℕ} (h : Primrec f) (p : Term)
  | bin {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) (p q : Term)

inductive Form where
  | eq (p q : Term)
  | mem (p : Term) (i : ℕ)
  | neg (p : Form)
  | both (p q : Form)
  | ex (p : Form)
  | setEx (p : Form)

def Form.imp (p q : Form) := (p.both q.neg).neg
def Form.iff (p q : Form) := (p.imp q).both (q.imp p)
def Form.or (p q : Form) := (p.neg.both q.neg).neg
def Form.all (p : Form) := p.neg.ex.neg
def Form.setAll (p : Form) := p.neg.setEx.neg

inductive Matrix : Form → Prop where
  | eq (p q : Term) : Matrix (.eq p q)
  | mem (p : Term) (i : ℕ) : Matrix (.mem p i)
  | neg {p} : Matrix p → Matrix p.neg
  | both {p q} : Matrix p → Matrix q → Matrix (p.both q)

variable (S : System)

def Term.eval (v : List S.Num) : Term → S.Num
  | .var i => v[i]?.getD S.zero
  | .zero => S.zero
  | .succ p => S.succ (p.eval v)
  | .un h p => S.un h (p.eval v)
  | .bin h p q => S.bin h (p.eval v) (q.eval v)

def Form.holds (v : List S.Num) (w : List (Set S.Num)) : Form → Prop
  | .eq p q => p.eval S v = q.eval S v
  | .mem p i => p.eval S v ∈ w[i]?.getD ∅
  | .neg p => ¬ p.holds v w
  | .both p q => p.holds v w ∧ q.holds v w
  | .ex p => ∃ a, p.holds (a::v) w
  | .setEx p => ∃ X ∈ S.sets, p.holds v (X::w)

namespace Form

variable (v : List S.Num) (w : List (Set S.Num)) (p q : Form)

theorem holds_imp : (p.imp q).holds S v w ↔ (p.holds S v w → q.holds S v w) := by
  simp only [imp,holds]
  tauto

theorem holds_or : (p.or q).holds S v w ↔ p.holds S v w ∨ q.holds S v w := by
  simp only [or,holds]
  tauto

theorem holds_iff : (p.iff q).holds S v w ↔ (p.holds S v w ↔ q.holds S v w) := by
  rw [iff,holds,holds_imp,holds_imp]
  exact iff_iff_implies_and_implies.symm

theorem holds_all : p.all.holds S v w ↔ ∀ a, p.holds S (a::v) w := by
  simp [all,holds]

theorem holds_setAll : p.setAll.holds S v w ↔ ∀ X ∈ S.sets, p.holds S v (X::w) := by
  simp [setAll,holds]

end Form

end Idempotent_Ultrafilters.Higher.Second
