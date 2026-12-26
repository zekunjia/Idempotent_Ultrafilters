module

public import Idempotent_Ultrafilters.JumpFuelRec

/-! # Fuel bounds for primitive recursive programs and specialized indices -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Nat.Partrec Denumerable

namespace Fuel

private theorem pair {f g : Code} {k n x y : ℕ}
    (a : Code.evaln k f n = some x) (b : Code.evaln k g n = some y) :
    Code.evaln k (.pair f g) n = some (Nat.pair x y) := by
  have lt := Code.evaln_bound (show x ∈ Code.evaln k f n from a)
  cases k with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ k =>
    rw [Code.evaln]
    simp [Nat.le_of_lt_succ lt, a, b]

private theorem comp {f g : Code} {k n x y : ℕ}
    (a : Code.evaln k f x = some y) (b : Code.evaln k g n = some x) :
    Code.evaln k (.comp f g) n = some y := by
  have lt := Code.evaln_bound (show x ∈ Code.evaln k g n from b)
  cases k with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ k =>
    rw [Code.evaln]
    simp [Nat.le_of_lt_succ lt, a, b]

theorem runs {f : ℕ → ℕ} (hf : Nat.Primrec f) : Runs f := by
  induction hf with
  | zero => exact ⟨.zero, Nat.succ, Primrec.succ, fun _ => by simp [Code.evaln]⟩
  | succ => exact ⟨.succ, Nat.succ, Primrec.succ, fun _ => by simp [Code.evaln]⟩
  | left => exact ⟨.left, Nat.succ, Primrec.succ, fun _ => by simp [Code.evaln]⟩
  | right => exact ⟨.right, Nat.succ, Primrec.succ, fun _ => by simp [Code.evaln]⟩
  | pair _ _ ih jh =>
    obtain ⟨cf,b,hb,eb⟩ := ih
    obtain ⟨cg,d,hd,ed⟩ := jh
    exact ⟨.pair cf cg, fun n => b n + d n, Primrec.nat_add.comp hb hd, fun n =>
      pair (more (eb n) (Nat.le_add_right _ _)) (more (ed n) (Nat.le_add_left _ _))⟩
  | @comp f g _ hg ih jh =>
    obtain ⟨cf,b,hb,eb⟩ := ih
    obtain ⟨cg,d,hd,ed⟩ := jh
    exact ⟨.comp cf cg, fun n => b (g n) + d n,
      Primrec.nat_add.comp (hb.comp (Primrec.nat_iff.mpr hg)) hd, fun n =>
      comp (more (eb (g n)) (Nat.le_add_right _ _)) (more (ed n) (Nat.le_add_left _ _))⟩
  | prec hf hg ih jh => exact prec hf hg ih jh

private theorem const {a w k : ℕ} (ha : a ≤ k) (hw : w ≤ k) :
    Code.evaln (k+1) (Code.const a) w = some a := by
  induction a with
  | zero => simp [Code.const, Code.evaln, hw]
  | succ a ih =>
    have h := Nat.le_of_succ_le ha
    exact comp (show Code.evaln (k+1) .succ a = some (a+1) by simp [Code.evaln,h]) (ih h)

private theorem specialized {c : Code} {a w k y : ℕ}
    (e : Code.evaln (k+1) c (Nat.pair a w) = some y)
    (ha : a ≤ k) (hw : w ≤ k) (hn : Nat.pair (index c a) w ≤ k) :
    Code.evaln (k+1) (ofNat Code (index c a)) (Nat.pair (index c a) w) = some y := by
  have l : Code.evaln (k+1) .left w = some w.unpair.1 := by simp [Code.evaln,hw]
  have r : Code.evaln (k+1) .right w = some w.unpair.2 := by simp [Code.evaln,hw]
  have idw : Code.evaln (k+1) Code.id w = some w := by
    simpa only [Code.id, Nat.pair_unpair] using pair l r
  rw [show ofNat Code (index c a) = Code.comp (c.curry a) .right from ofNat_encode _]
  exact comp (comp e (pair (const ha hw) idw))
    (by simp [Code.evaln,hn])

end Fuel

theorem evaln_fuel {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ (c : Code) (b : ℕ → ℕ), Primrec b ∧ ∀ x, Code.evaln (b x) c x = some (f x) :=
  Fuel.runs (Primrec.nat_iff.mp hf)

/-- The budget is a primitive recursive function of the parameter and
certificate alone, including the cost of specializing the program. -/
theorem index_fuel {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ (c : Code) (b : ℕ → ℕ), Primrec b ∧ ∀ a w,
      Code.evaln (b (Nat.pair a w)) (ofNat Code (index c a)) (Nat.pair (index c a) w) =
        some (f (Nat.pair a w)) := by
  obtain ⟨c,b,hb,eb⟩ := evaln_fuel hf
  let k (a w : ℕ) := Nat.pair (index c a) w + a + w + b (Nat.pair a w)
  have hk : Primrec₂ k := by
    have n := Primrec₂.natPair.comp (index_primrec.comp (Primrec.const c) Primrec.fst)
      (Primrec.snd (α := ℕ) (β := ℕ))
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp n Primrec.fst)
      Primrec.snd) (hb.comp Primrec₂.natPair)).to₂
  refine ⟨c,fun n => Nat.unpaired k n + 1, Primrec.succ.comp (Primrec₂.unpaired.mpr hk),?_⟩
  intro a w
  simp only [Nat.unpaired, Nat.unpair_pair]
  exact Fuel.specialized (Fuel.more (eb _) (show b (Nat.pair a w) ≤ k a w + 1 by
    unfold k; omega)) (by unfold k; omega) (by unfold k; omega) (by unfold k; omega)

end Idempotent_Ultrafilters.Higher.Internal.Jump
