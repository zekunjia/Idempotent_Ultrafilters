module

public import Idempotent_Ultrafilters.NumericalIndex
public import Idempotent_Ultrafilters.JumpDefine

/-! # Uniform index translations between the three oracle halting problems -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Lambda.Henkin.Frame (indexNat indexNat_pr)
open Nat.Partrec Denumerable Encodable
open Truth (Rel)

/-- Specialization retains the certificate, ignoring the new input. -/
theorem halts_specialize (B : Rel) (e x n : ℕ) :
    Halts B (indexNat e x) n ↔ Halts B e x := by
  have h (w) : (ofNat Code (indexNat e x)).eval (Nat.pair n w) =
      (ofNat Code e).eval (Nat.pair x w) := by
    rw [show ofNat Code (indexNat e x) = Code.comp ((ofNat Code e).curry x) .right
      from ofNat_encode _]
    rw [Code.eval]
    change (Part.some (Nat.pair n w).unpair.2).bind ((ofNat Code e).curry x).eval = _
    rw [Nat.unpair_pair]
    exact (Part.bind_some w (fun a => ((ofNat Code e).curry x).eval a)).trans
      (Code.eval_curry _ _ _)
  simp only [Halts,h]

def fixedJump (B : Rel) : Rel := fun e => Halts B e 0

def pairJump (B : Rel) : Rel := fun i => Halts B i.unpair.2 i.unpair.1

/-- The four translators are independent of the set oracle. -/
theorem translations :
    ∃ f g u v : ℕ → ℕ, Primrec f ∧ Primrec g ∧ Primrec u ∧ Primrec v ∧
      ∀ B i, (fixedJump B (f i) ↔ jump B i) ∧ (jump B (g i) ↔ fixedJump B i) ∧
        (pairJump B (u i) ↔ jump B i) ∧ (jump B (v i) ↔ pairJump B i) := by
  refine ⟨fun i => indexNat i i, fun i => indexNat i 0, fun i => Nat.pair i i,
    fun i => indexNat i.unpair.2 i.unpair.1, indexNat_pr.comp Primrec.id Primrec.id,
    indexNat_pr.comp Primrec.id (Primrec.const _), Primrec₂.natPair.comp Primrec.id Primrec.id,
    indexNat_pr.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair),
    fun B i => ⟨halts_specialize B i i 0,halts_specialize B i 0 _,?_,halts_specialize B _ _ _⟩⟩
  simp only [pairJump,Nat.unpair_pair,jump]

/-- The zero-input evaluator may run a specialization at its own index:
the input is discarded by the specialized program. -/
theorem fixed_dispatch (B : Rel) (e : ℕ) :
    fixedJump B e ↔
      ((∃ c a, e = indexNat c a) → jump B e) ∧
      ((¬∃ c a, e = indexNat c a) → jump B (indexNat e 0)) := by
  have h : jump B (indexNat e 0) ↔ fixedJump B e := halts_specialize B e 0 _
  by_cases d : ∃ c a, e = indexNat c a
  · rw [and_iff_left (fun k => (k d).elim),imp_iff_right d]
    obtain ⟨c,a,rfl⟩ := d
    exact (halts_specialize B c a 0).trans (halts_specialize B c a _).symm
  · exact ⟨fun t => ⟨fun b => (d b).elim,fun _ => h.mpr t⟩,fun t => h.mp (t.2 d)⟩

end Idempotent_Ultrafilters.Higher.Internal.Jump
