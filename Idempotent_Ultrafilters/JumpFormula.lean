module

public import Idempotent_Ultrafilters.JumpMachine

/-!
# Numbered arithmetic with primitive recursive substitutions

Assignments are numbers. A binder extends the current assignment by
pairing. The substitution instruction is annotated by an actual ordinary
program for its primitive recursive map. Its code, not the map itself,
is stored in a formula number. The rank is included in each table key.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Encodable Denumerable Nat.Partrec
open Truth (Rel Primitive)

inductive Formula where
  | zero
  | read
  | neg (p : Formula)
  | both (p q : Formula)
  | ex (p : Formula)
  | pre (f : ℕ → ℕ) (hf : Primrec f) (p : Formula)

namespace Formula

def eval (B : Rel) : Formula → Rel
  | .zero, n => n = 0
  | .read, n => B n
  | .neg p, n => ¬ p.eval B n
  | .both p q, n => p.eval B n ∧ q.eval B n
  | .ex p, n => ∃ m, p.eval B (Nat.pair n m)
  | .pre f _ p, n => p.eval B (f n)

def rank : Formula → ℕ
  | .zero | .read => 0
  | .neg p | .ex p | .pre _ _ p => p.rank + 1
  | .both p q => p.rank + q.rank + 1

noncomputable def code : Formula → ℕ
  | .zero => Nat.pair 0 0
  | .read => Nat.pair 1 0
  | .neg p => Nat.pair 2 p.code
  | .both p q => Nat.pair 3 (Nat.pair p.code q.code)
  | .ex p => Nat.pair 4 p.code
  | .pre _ h p => Nat.pair 5 (Nat.pair (encode (program h)) p.code)

noncomputable def key (p : Formula) (n : ℕ) := (p.rank,p.code,n)

def subst : Formula → Formula → Formula
  | .zero, _ => .zero
  | .read, q => q
  | .neg p, q => .neg (p.subst q)
  | .both p r, q => .both (p.subst q) (r.subst q)
  | .ex p, q => .ex (p.subst q)
  | .pre f h p, q => .pre f h (p.subst q)

theorem subst_eval (p q : Formula) (B : Rel) (n : ℕ) :
    (p.subst q).eval B n ↔ p.eval (q.eval B) n := by
  induction p generalizing n <;> simp_all [eval,subst]

/-- Substitution operates directly on the rank and the numerical formula code. -/
theorem subst_effective (p : Formula) :
    ∃ g : ℕ × ℕ → ℕ × ℕ, Primrec g ∧
      ∀ q, g (q.rank,q.code) = ((p.subst q).rank,(p.subst q).code) := by
  induction p with
  | zero => exact ⟨_,Primrec.const (0,Nat.pair 0 0),fun _ => rfl⟩
  | read => exact ⟨_,Primrec.id,fun _ => rfl⟩
  | neg p ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨fun z => ((g z).1+1,Nat.pair 2 (g z).2),
        (Primrec.succ.comp (Primrec.fst.comp hg)).pair
          (Primrec₂.natPair.comp (Primrec.const 2) (Primrec.snd.comp hg)),?_⟩
    intro q
    simp only [he, subst, rank, code]
  | ex p ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨fun z => ((g z).1+1,Nat.pair 4 (g z).2),
        (Primrec.succ.comp (Primrec.fst.comp hg)).pair
          (Primrec₂.natPair.comp (Primrec.const 4) (Primrec.snd.comp hg)),?_⟩
    intro q
    simp only [he, subst, rank, code]
  | both p q ih jh =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨f,hf,hk⟩ := jh
    refine ⟨_,(Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp hg)
      (Primrec.fst.comp hf))).pair (Primrec₂.natPair.comp (Primrec.const 3)
        (Primrec₂.natPair.comp (Primrec.snd.comp hg) (Primrec.snd.comp hf))),?_⟩
    intro u
    simp only [he,hk,subst,rank,code]
  | pre f h p ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,(Primrec.succ.comp (Primrec.fst.comp hg)).pair
      (Primrec₂.natPair.comp (Primrec.const 5)
        (Primrec₂.natPair.comp (Primrec.const (encode (program h))) (Primrec.snd.comp hg))),?_⟩
    intro u
    simp only [he,subst,rank,code]

def unroll (p : Formula) : ℕ → Formula
  | 0 => .read
  | i+1 => p.subst (p.unroll i)

theorem unroll_effective (p : Formula) :
    Primrec (fun i => ((p.unroll i).rank,(p.unroll i).code)) := by
  obtain ⟨g,hg,he⟩ := p.subst_effective
  refine (Primrec.nat_rec₁ (f := fun _ z => g z) (read.rank,read.code)
    (hg.comp Primrec.snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih,he,unroll]

end Formula

abbrev Table := ℕ × ℕ × ℕ → Prop

/-- Local Tarski clauses, for every valid formula and numerical assignment. -/
structure Sat (B : Rel) (T : Table) : Prop where
  zero : ∀ n, T (Formula.zero.key n) ↔ n = 0
  read : ∀ n, T (Formula.read.key n) ↔ B n
  neg : ∀ p n, T ((Formula.neg p).key n) ↔ ¬ T (p.key n)
  both : ∀ p q n, T ((Formula.both p q).key n) ↔ T (p.key n) ∧ T (q.key n)
  ex : ∀ p n, T ((Formula.ex p).key n) ↔ ∃ m, T (p.key (Nat.pair n m))
  pre : ∀ f h p n, T ((Formula.pre f h p).key n) ↔ T (p.key (f n))

def HasTruth (D : Domain) (B : Rel) : Prop := ∃ T, Coded D T ∧ Sat B T

def TruthSets (D : Domain) : Prop := ∀ B, Coded D B → HasTruth D B

variable {D : Domain} {B : Rel} {T : Table}

theorem sat_iff : Sat B T ↔ ∀ p : Formula, ∀ n, T (p.key n) ↔ p.eval B n := by
  constructor
  · intro h p n
    induction p generalizing n with
    | zero => exact h.zero n
    | read => exact h.read n
    | neg p ih => exact (h.neg p n).trans (not_congr (ih n))
    | both p q ih jh => exact (h.both p q n).trans (and_congr (ih n) (jh n))
    | ex p ih => exact (h.ex p n).trans (exists_congr fun _ => ih _)
    | pre f hf p ih => exact (h.pre f hf p n).trans (ih _)
  · intro h
    constructor <;> intros <;> simp only [h, Formula.eval]

theorem HasTruth.iterate (H : Primitive D) (h : HasTruth D B) (p : Formula) :
    ∃ Y : ℕ → Rel, Coded D (fun z : ℕ × ℕ => Y z.1 z.2) ∧
      (∀ n, Y 0 n ↔ B n) ∧ (∀ r n, Y (r+1) n ↔ p.eval (Y r) n) := by
  obtain ⟨T,cT,hT⟩ := h
  let Y := fun r => (p.unroll r).eval B
  refine ⟨Y,?_,fun _ => Iff.rfl,fun r n => p.subst_eval _ B n⟩
  have g := p.unroll_effective.comp (Primrec.fst (β := ℕ))
  refine (H.map cT ((Primrec.fst.comp g).pair
    ((Primrec.snd.comp g).pair Primrec.snd))).of_iff fun a => ?_
  exact sat_iff.mp hT (p.unroll a.1) a.2

end Idempotent_Ultrafilters.Higher.Internal.Jump
