module

public import Idempotent_Ultrafilters.LambdaIteration
public import Idempotent_Ultrafilters.LambdaBetaLift
public import Idempotent_Ultrafilters.LambdaRecFormula

/-! # Finite computation histories at arbitrary internal lengths -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {C : Frame} {f g : C.Num → C.Num} {k : ℕ → ℕ → ℕ}

theorem traceRec_iff (h : Primrec₂ k) (z n w : C.Num)
    (hz : C.binary h z C.zero = f z)
    (hs : ∀ i, C.binary h z (C.succ i) = g (C.pair z (C.pair i (C.binary h z i)))) :
    (∃ b, C.traceRec f g z n w b) ↔ C.binary h z n = w := by
  constructor
  · rintro ⟨b,base,step,out⟩
    let P (i : C.Num) := C.LE i n → C.binary h z i = C.binary Beta.get_pr b i
    have d : Numeric C [N] fun e => P e.2 :=
      (Poly.last.le (.const n)).imp
        (Numeric.eq ((Poly.const z).binary h Poly.last)
          ((Poly.const b).binary Beta.get_pr Poly.last))
    have eq : ∀ i, P i := by
      apply Numeric.induct (P := P) d (fun _ => hz.trans base.symm)
      intro i ih l
      have e := (C.succ_le i n).mp l
      rw [step i e,hs,ih e.le]
    exact (eq n (.refl _)).trans out
  · intro e
    obtain ⟨b,t⟩ := C.beta_sequence h z n
    have read (i) (l : C.LE i n) : C.binary Beta.get_pr b i = C.binary h z i :=
      t i ((C.lt_succ n).of_ge l)
    refine ⟨b,(read _ (C.zero_le _)).trans hz,?_,(read _ (.refl _)).trans e⟩
    intro i lt
    rw [read _ ((C.succ_le i n).mpr lt),hs,read _ lt.le]

theorem DefFn.recursion (a : C.DefFn f) (d : C.DefFn g) (h : Primrec₂ k)
    (hz : ∀ z, C.binary h z C.zero = f z)
    (hs : ∀ z i, C.binary h z (C.succ i) = g (C.pair z (C.pair i (C.binary h z i)))) :
    C.DefFn (fun x => C.binary h (C.left x) (C.right x)) := by
  obtain ⟨q,b⟩ := a.traceRec d
  refine ⟨q,fun B Y z w => (b B Y _).trans ?_⟩
  simp only [left_pair,right_pair]
  exact traceRec_iff h _ _ _ (hz _) (hs _)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
