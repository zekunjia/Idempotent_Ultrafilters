module

public import Idempotent_Ultrafilters.JumpMachine

/-! # Primitive recursive fuel for the recursion constructor

The budget pays for both the current numerical address and the budget
of the subroutine called on the previous *value*. In addition, each
recursive descent consumes one unit of fuel.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump.Fuel

open Nat.Partrec

def Runs (f : ℕ → ℕ) : Prop :=
  ∃ (c : Code) (b : ℕ → ℕ), Primrec b ∧ ∀ n, Code.evaln (b n) c n = some (f n)

theorem more {c : Code} {n x k l : ℕ} (e : Code.evaln k c n = some x) (h : k ≤ l) :
    Code.evaln l c n = some x :=
  Code.evaln_mono h (show x ∈ Code.evaln k c n from e)

private def value (f g : ℕ → ℕ) (z : ℕ) : ℕ → ℕ :=
  Nat.rec (f z) (fun i v => g (Nat.pair z (Nat.pair i v)))

private def budget (v : ℕ → ℕ → ℕ) (b d : ℕ → ℕ) (z : ℕ) : ℕ → ℕ :=
  Nat.rec (Nat.pair z 0 + b z + 1) fun i t =>
    Nat.pair z (i+1) + d (Nat.pair z (Nat.pair i (v z i))) + t + 1

private theorem budget_pr {v : ℕ → ℕ → ℕ} {b d : ℕ → ℕ}
    (hv : Primrec₂ v) (hb : Primrec b) (hd : Primrec d) : Primrec₂ (budget v b d) := by
  have a : Primrec (fun x : ℕ × ℕ × ℕ => Nat.pair x.1 (x.2.1+1)) :=
    Primrec₂.natPair.comp Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  have f : Primrec (fun x : ℕ × ℕ × ℕ => Nat.pair x.1 (Nat.pair x.2.1 (v x.1 x.2.1))) :=
    Primrec₂.natPair.comp Primrec.fst (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (hv.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
  exact Primrec.nat_rec (g := fun z x => Nat.pair z (x.1+1) +
    d (Nat.pair z (Nat.pair x.1 (v z x.1))) + x.2 + 1)
    (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)) hb))
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_add.comp a (hd.comp f))
      (Primrec.snd.comp Primrec.snd))).to₂

theorem prec {f g : ℕ → ℕ} (hf : Nat.Primrec f) (hg : Nat.Primrec g)
    (pf : Runs f) (pg : Runs g) :
    Runs (Nat.unpaired fun z n =>
      n.rec (f z) fun i v => g (Nat.pair z (Nat.pair i v))) := by
  obtain ⟨cf,b,hb,eb⟩ := pf
  obtain ⟨cg,d,hd,ed⟩ := pg
  have hv : Primrec₂ (value f g) := Primrec₂.unpaired'.mp (hf.prec hg)
  refine ⟨.prec cf cg, Nat.unpaired (budget (value f g) b d),
    Primrec₂.unpaired.mpr (budget_pr hv hb hd), ?_⟩
  suffices ∀ z n, Code.evaln (budget (value f g) b d z n) (.prec cf cg) (Nat.pair z n) =
      some (value f g z n) by
    intro x
    simpa only [Nat.pair_unpair, Nat.unpaired, value] using this x.unpair.1 x.unpair.2
  intro z n
  induction n with
  | zero =>
    let k := Nat.pair z 0 + b z
    change Code.evaln (k+1) _ _ = some (f z)
    have e := more (eb z) (show b z ≤ k+1 by unfold k; omega)
    have a : Nat.pair z 0 ≤ k := Nat.le_add_right _ _
    rw [Code.evaln]
    simp [a, e]
  | succ i ih =>
    let t := budget (value f g) b d z i
    let x := Nat.pair z (Nat.pair i (value f g z i))
    let k := Nat.pair z (i+1) + d x + t
    change Code.evaln (k+1) _ _ = some (g x)
    have e := more (ed x) (show d x ≤ k+1 by unfold k; omega)
    have prev := more ih (show t ≤ k by unfold k; omega)
    have a : Nat.pair z (i+1) ≤ k := by unfold k; omega
    rw [Code.evaln]
    simp [a, prev, e, x]

end Idempotent_Ultrafilters.Higher.Internal.Jump.Fuel
