module

public import Idempotent_Ultrafilters.LambdaStrictEval
public import Idempotent_Ultrafilters.LambdaStrictReify

/-! # The step equation at a pair of fresh numerical variables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ : Ctx} {r : Subst Δ Θ} {e : Store Γ Δ} {d : Store Γ Θ}

theorem Match.recStep (h : Match r e d) (a : Map r) (x : Term Γ N)
    (f : Term Γ (N ⇒ₜ R)) (i : Term Γ N) :
    Rel N r (Strict.eval (.recursor x f i.succ) e)
      (Strict.eval ((f.app i).app (.recursor x f i)) d) := by
  let recTerm := Term.recursor x f i
  let n : Term Δ N := Strict.eval i e
  let w : Term Δ N := Strict.eval recTerm e
  let b := steps (Strict.run f e)
  have hn := h.eval a i
  have hw := h.eval a recTerm
  have st := Conv.step (h.eval a x).1 ((h.run f).steps a).source hn.1
  let u : Subst (N::N::Δ) Θ :=
    seq (seq (Subst.single w.wk) (Subst.single n)) r
  have m : Map u := Map.seq (Map.seq (Map.single hw.1.wk) (Map.single hn.1)) a
  have sq : Square r (seq shift shift) Term.var u := by
    unfold Square
    rw [seq_right]
    rfl
  have firstArg : Agrees u (.var (.succ .zero)) (readN (Strict.run i d)) :=
    ⟨.var (.inl rfl) _,hn.2⟩
  have secondArg : Agrees u (.var .zero) (readN (Strict.run recTerm d)) := by
    refine ⟨.var (.inl rfl) _,?_⟩
    change Conv ((w.wk.inst n).subst r) (Strict.eval recTerm d)
    rw [Term.drop_wk]
    exact hw.2
  have action := h.run f (seq shift shift) Term.var u (Map.shift.seq Map.shift) Map.id m sq
    _ _ ((h.run i).replaceN a firstArg) _ _ ((h.run recTerm).replaceN a secondArg)
  refine ⟨st.left,(st.subst a).trans ?_⟩
  change Conv (((b.inst w.wk).inst n).subst r) _
  rw [Term.inst,Term.inst,Term.subst_subst b,Term.subst_subst b]
  exact action.2

end Idempotent_Ultrafilters.Higher.Lambda.Strict
