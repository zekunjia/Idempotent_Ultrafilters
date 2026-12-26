module

public import Idempotent_Ultrafilters.FcSatSyntax
public import Idempotent_Ultrafilters.FcInterleave
public import Idempotent_Ultrafilters.FcCompleteness
public import Idempotent_Ultrafilters.FcOpposite
public import Idempotent_Ultrafilters.NumericalLocalProjection

/-! # Satisfaction queries with a free functional in the combinator calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Ty Chain
open Lambda.Henkin (Frame)

def isCode (n : Term Γ N) : Form Γ :=
  let p := (un _ (Primrec.fst.comp Primrec.unpair)).atNum n
  let s := (un _ (Primrec.snd.comp Primrec.unpair)).atNum n
  .eq (test₂ _ Internal.SatLang.clip_pr p s) s

def satisfied (B X : Term Γ R) (n : Term Γ N) : Form Γ :=
  .ex R (.and (satisfies (interleave B X).wk (.var .here))
    (isZero ((Term.var .here).atNum n.wk)))

def codedQueries : Form [] :=
  let u : Term [N,R,F] F := .var (.there (.there .here))
  let p : Form [R,N,R,F] := satisfied (.var (.there (.there .here))) (.var .here)
    (.var (.there .here))
  .all F (.imp (free (.var .here)) (.all R (.all N
    (.imp (isCode (.var .here)) (disagreement u p)))))

namespace Chain.Framed

variable {rules : ArithmeticRules} {C : Chain rules} {indexed : Bool}
  {e : Assignment C.tower Γ} (f : C.Framed indexed)

theorem holds_isCode (n : Term Γ N) :
    C.Holds e (isCode n) ↔ f.model.Valid (C.val e n) :=
  holds_eq

theorem holds_satisfied (B X : Term Γ R) (n : Term Γ N) (d : f.model.Valid (C.val e n)) :
    C.Holds e (satisfied B X n) ↔
      Frame.asserts (C := f.model) (C.val e B) (C.val e n) (C.val e X) := by
  have eq : (fun z => apply C 0 N (C.val e (interleave B X)) z = C.zero) =
      f.model.mixed (C.val e B) (C.val e X) :=
    _root_.funext fun i => propext (f.val_interleave B X i)
  erw [satisfied, holds_ex, Frame.asserts_valid _ _ d, f.reals.exists]
  apply exists_congr
  intro t
  rw [holds_and, f.holds_satisfies, holds_isZero, f.val_atNum]
  erw [val_wk (e := e) (interleave B X) t, val_wk (e := e) n t, eq]
  exact Iff.rfl

variable [f.model.SyntaxLaws] [f.model.DomainLaws] [f.model.Odd]

include f

theorem satisfies_disagreement {u : Term Γ F}
    (hu : C.Free (C.val e u)) (B : Term Γ R) (n : Term Γ N) (d : C.Holds e (isCode n)) :
    C.Holds e (disagreement u (satisfied B.wk (.var .here) n.wk)) := by
  have valid := (f.holds_isCode n).mp d
  obtain ⟨X,b,k⟩ := (f.tests hu).local_conflict (C.val e B) (C.val e n)
  obtain ⟨x,rfl⟩ := f.reals X
  rw [f.holds_disagreement]
  refine ⟨x,b,?_⟩
  have q : f.model.Valid (C.val (Assignment.cons x e) n.wk) := by rwa [val_wk]
  rw [f.holds_satisfied _ _ _ q, val_wk, val_wk]
  exact k

theorem queries {a : Assignment C.tower []} : C.Holds a codedQueries := by
  simp only [codedQueries,holds_all,holds_imp]
  intro u hu b n d
  apply f.satisfies_disagreement (u := (.var (.there (.there .here))))
    _ (.var (.there .here)) (.var .here) d
  exact free_of_holds hu

end Chain.Framed

variable {C : Chain} {e : Assignment C.tower Γ}

theorem holds_isCode (n : Term Γ N) :
    C.Holds e (isCode n) ↔ C.frame.Valid (C.val e n) :=
  C.indexedFrame.holds_isCode n

theorem holds_satisfied (B X : Term Γ R) (n : Term Γ N) (d : C.frame.Valid (C.val e n)) :
    C.Holds e (satisfied B X n) ↔
      Frame.asserts (C := C.frame) (C.val e B) (C.val e n) (C.val e X) :=
  C.indexedFrame.holds_satisfied B X n d

theorem satisfies_disagreement {u : Term Γ F}
    (hu : C.Free (C.val e u)) (B : Term Γ R) (n : Term Γ N) (d : C.Holds e (isCode n)) :
    C.Holds e (disagreement u (satisfied B.wk (.var .here) n.wk)) :=
  C.indexedFrame.satisfies_disagreement hu B n d

theorem coded_queries : Proves [] codedQueries := by
  apply complete
  intro D a _
  exact D.indexedFrame.queries

end Idempotent_Ultrafilters.Higher.Fc.Henkin
