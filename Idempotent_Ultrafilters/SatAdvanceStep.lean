module

public import Idempotent_Ultrafilters.SatUpdate
public import Idempotent_Ultrafilters.SatClauses
public import Idempotent_Ultrafilters.LambdaOpRows

/-! # Propagation of agreement through one satisfaction update -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable (C : Frame indexed) [C.DomainLaws]

theorem neg_lt (p : C.Num) : C.LT p (C.pair (C.numeral 3) p) := by
  cases indexed with
  | false => exact C.domainRules.negBefore p C.zero C.zero C.zero
  | true =>
    have a := Computes.var C (fun _ => p) 0
    exact (a.lt ((Computes.num C _ 3).binary a Primrec₂.natPair)).valid fun _ =>
      Internal.Jump.Prefix.operand _ (by decide)

theorem both_lt (p q : C.Num) :
    C.LT p (C.pair (C.numeral 4) (C.pair p q)) ∧
    C.LT q (C.pair (C.numeral 4) (C.pair p q)) := by
  cases indexed with
  | false => exact C.domainRules.bothBefore p q C.zero C.zero
  | true =>
    have a := Computes.var C (args2 p q)
    have b := (Computes.num C _ 4).binary ((a 0).binary (a 1) Primrec₂.natPair) Primrec₂.natPair
    exact (((a 0).lt b).and ((a 1).lt b)).valid fun _ =>
      ⟨Internal.SatLang.operand_left _ _ (by decide), Internal.SatLang.operand_right _ _ (by decide)⟩

theorem quant_lt (i p : C.Num) : C.LT p (C.pair (C.numeral 5) (C.pair i p)) := by
  cases indexed with
  | false => exact C.domainRules.quantBefore i p C.zero C.zero
  | true =>
    have a := Computes.var C (args2 i p)
    have b := (Computes.num C _ 5).binary ((a 0).binary (a 1) Primrec₂.natPair) Primrec₂.natPair
    exact ((a 1).lt b).valid fun _ => Internal.SatLang.operand_right _ _ (by decide)

omit [C.DomainLaws] in
theorem formula_tag (k : C.Num) : k = C.numeral 0 ∨ k = C.numeral 1 ∨
    (k = C.numeral 2 ∨ C.LE (C.numeral 6) k) ∨ k = C.numeral 3 ∨
    k = C.numeral 4 ∨ k = C.numeral 5 := by
  by_cases d : C.LE (C.numeral 6) k
  · exact .inr (.inr (.inl (.inr d)))
  obtain ⟨i,h,rfl⟩ := C.below_numeral 6 d
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  exact e.imp (congrArg _) (Or.imp (congrArg _) (Or.imp (fun m => .inl (congrArg _ m))
    (Or.imp (congrArg _) (Or.imp (congrArg _) (congrArg _)))))

/-- The two predicates need not coincide: compound formulas are evaluated
using the preceding row. A satisfaction predicate is a stationary instance. -/
structure Advance (A : C.Num → Prop) (I J : C.Num → C.Num → Prop) : Prop where
  eqn : ∀ t u s, J (C.pair (C.numeral 0) (C.pair t u)) s ↔ C.tv s t = C.tv s u
  less : ∀ t u s, J (C.pair (C.numeral 1) (C.pair t u)) s ↔ C.LT (C.tv s t) (C.tv s u)
  pred : ∀ k t s, k = C.numeral 2 ∨ C.LE (C.numeral 6) k →
    (J (C.pair k t) s ↔ A (C.tv s t))
  neg : ∀ p s, J (C.pair (C.numeral 3) p) s ↔ ¬ I p s
  both : ∀ p q s, J (C.pair (C.numeral 4) (C.pair p q)) s ↔ I p s ∧ I q s
  quant : ∀ i p s, J (C.pair (C.numeral 5) (C.pair i p)) s ↔ ∃ m, I p (C.put s i m)

theorem update_advance (Y : C.Num → Prop) :
    C.Advance (fun n => Y (C.oracle n)) (fun p s => Y (C.cell p s))
      (fun p s => C.update.eval Y (C.cell p s)) :=
  ⟨C.update_0 Y, C.update_1 Y, C.update_pred Y, C.update_3 Y, C.update_4 Y, C.update_5 Y⟩

variable {C} {A B : C.Num → Prop}

omit [C.DomainLaws] in
theorem Clauses.advance {T : C.Real} (h : C.Clauses A T) :
    C.Advance A (C.satAt T) (C.satAt T) :=
  ⟨h.eqn,h.less,h.pred,h.neg,h.both,h.quant⟩

theorem Advance.compare {I J K L : C.Num → C.Num → Prop} {r : C.Num}
    (a : C.Advance A I J) (b : C.Advance B K L) (base : ∀ n, A n ↔ B n)
    (prev : ∀ p s, C.LT p r → (I p s ↔ K p s))
    (p s : C.Num) (lt : C.LT p (C.succ r)) : J p s ↔ L p s := by
  have le : C.LE p r := (C.le_succ_split _ _ lt.le).resolve_right
    (fun e => lt (e.symm ▸ LE.refl _))
  obtain ⟨k,t,rfl⟩ : ∃ k t, C.pair k t = p := ⟨_,_,C.pair_left_right p⟩
  obtain ⟨i,j,rfl⟩ : ∃ i j, C.pair i j = t := ⟨_,_,C.pair_left_right t⟩
  rcases C.formula_tag k with rfl | rfl | hk | rfl | rfl | rfl
  · rw [a.eqn,b.eqn]
  · rw [a.less,b.less]
  · rw [a.pred _ _ _ hk,b.pred _ _ _ hk,base]
  · rw [a.neg,b.neg,prev _ _ ((C.neg_lt _).of_le le)]
  · obtain ⟨u,v⟩ := C.both_lt i j
    rw [a.both,b.both,prev i s (u.of_le le),prev j s (v.of_le le)]
  · rw [a.quant,b.quant]
    exact exists_congr fun _ => prev _ _ ((C.quant_lt i j).of_le le)

theorem update_step {Y Z : C.Num → Prop} {r : C.Num}
    (base : ∀ n, Y (C.oracle n) ↔ Z (C.oracle n))
    (prev : ∀ p s, C.LT p r → (Y (C.cell p s) ↔ Z (C.cell p s)))
    (p s : C.Num) (lt : C.LT p (C.succ r)) :
    C.update.eval Y (C.cell p s) ↔ C.update.eval Z (C.cell p s) :=
  (C.update_advance Y).compare (C.update_advance Z) base prev p s lt

omit [C.DomainLaws] in
theorem rows_oracle {Y : C.Num → C.Num → Prop}
    (rows : C.update.Rows (fun z => A (C.right z)) Y) (d : Binary C Y)
    (r n : C.Num) : Y r (C.oracle n) ↔ A n := by
  have test : Numeric C [N] (fun e => Y e.2 (C.oracle n) ↔ Y C.zero (C.oracle n)) :=
    (d.on Poly.last (.const _)).iff (d.on (.const _) (.const _))
  have stable : ∀ i, Y i (C.oracle n) ↔ Y C.zero (C.oracle n) := by
    apply Numeric.induct (P := fun i => Y i (C.oracle n) ↔ Y C.zero (C.oracle n)) test Iff.rfl
    intro i ih
    exact (rows.2 i _).trans ((C.update_oracle _ _).trans ih)
  exact (stable r).trans ((rows.1 _).trans (iff_of_eq (congrArg A (C.right_pair _ _))))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
