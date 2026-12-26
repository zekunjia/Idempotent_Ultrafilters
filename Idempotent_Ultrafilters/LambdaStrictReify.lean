module

public import Idempotent_Ultrafilters.LambdaStrictReflect

/-! # Reifying families in the observable sorts

The relation need not assert naturality of either family in isolation.
Instead its source is sampled at a fresh variable. Extending a square
by the actual argument relates this sample to the required output.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Strict

variable {Γ Δ Θ Ξ Ω : Ctx} {σ : Ty}
variable {r : Subst Γ Δ} {q : Subst Ω Δ}

private def extend (s : Subst Γ Δ) (a : Term Δ σ) : Subst (σ :: Γ) Δ :=
  seq (Subst.lift s) (Subst.single a)

private theorem extend_map (m : Map r) {a : Term Δ σ} (b : Fit a) :
    Map (extend r a) := Map.seq m.lift (Map.single b)

private theorem extend_square (r : Subst Γ Δ) (t : Subst Δ Ξ) (a : Term Ξ σ) :
    Square r shift t (extend (seq r t) a) := by
  funext _ v
  exact ((seq r t v).drop_wk a)

private theorem extend_new {u : Subst Θ Ξ} {a : Term Θ σ} {b : Term Ξ σ}
    (s : Small σ) (r : Subst Γ Ξ) (h : Agrees u a b) :
    Agrees (extend r (a.subst u)) (.var .zero) b :=
  ⟨.var s _,h.eqn⟩

private theorem after_beta {s : Subst Ω Θ} {t : Subst Δ Ξ} {u : Subst Θ Ξ}
    (k : Arg σ) (m : Map r) (b : Map t) (c : Map u) (e : Square q s t u)
    {a : Term Ω (σ ⇒ₜ N)} {f : Term (σ :: Γ) N} {i : Term Θ σ}
    (eqn : Conv (a.subst q) (f.lam.subst r)) (hf : Fit f) (hi : Fit i) :
    Conv (((a.subst s).app i).subst u)
      (f.subst (extend (seq r t) (i.subst u))) := by
  have g := eqn.subst b
  rw [Term.subst_subst f.lam] at g
  have j := hi.subst c
  rw [Term.subst, e.term]
  have beta := Conv.beta k (hf.subst (Map.lift (m.seq b))) j
  rw [Term.inst,Term.subst_subst] at beta
  exact (Conv.app k g j).trans beta

namespace Along

theorem replaceN {x : Family N Γ} {y : Family N Δ} (h : Along r x y) (m : Map r)
    {a : Term Ω N} (d : Agrees q a (Strict.readN y)) :
    Along q (number a) y := by
  intro Θ Ξ s t u b c _ e
  have w := h Term.var t (seq r t) Map.id c (m.seq c) rfl
  refine ⟨d.source.subst b,?_⟩
  change Conv ((a.subst s).subst u) _
  rw [e.term]
  have v := (d.eqn.trans (h.readN m).eqn.symm).subst c
  rw [Term.subst_subst (Strict.readN x)] at v
  exact v.trans w.2

theorem reifyN {x : Family N Γ} {y : Family N Δ} (h : Along r x y) (m : Map r) :
    Along r (number (Strict.readN x)) y := h.replaceN m (h.readN m)

theorem replaceR {x : Family R Γ} {y : Family R Δ} (h : Along r x y) (m : Map r)
    {a : Term Ω R} (d : Agrees q a (Strict.readR y)) :
    Along q (real a) y := by
  intro Θ Ξ s t u b c l e i j z
  change Along u i j at z
  have k := z.readN l
  have w := h shift t (extend (seq r t) ((Strict.readN i).subst u))
    Map.shift c (extend_map (m.seq c) k.eqn.left) (extend_square r t _)
    _ _ (z.replaceN l (extend_new (.inl rfl) _ k))
  refine ⟨.app (.inl rfl) (d.source.subst b) k.source,?_⟩
  exact (after_beta (.inl rfl) m c l e
    (d.eqn.trans (h.readR m).eqn.symm) w.1 k.source).trans w.2

theorem reifyR {x : Family R Γ} {y : Family R Δ} (h : Along r x y) (m : Map r) :
    Along r (real (Strict.readR x)) y := h.replaceR m (h.readR m)

theorem replaceF {x : Family F Γ} {y : Family F Δ} (h : Along r x y) (m : Map r)
    {a : Term Ω F} (d : Agrees q a (Strict.readF y)) :
    Along q (functional a) y := by
  intro Θ Ξ s t u b c l e i j z
  change Along u i j at z
  have k := z.readR l
  have w := h shift t (extend (seq r t) ((Strict.readR i).subst u))
    Map.shift c (extend_map (m.seq c) k.eqn.left) (extend_square r t _)
    _ _ (z.replaceR l (extend_new (.inr (.inl rfl)) _ k))
  refine ⟨.app (.inr rfl) (d.source.subst b) k.source,?_⟩
  exact (after_beta (.inr rfl) m c l e
    (d.eqn.trans (h.readF m).eqn.symm) w.1 k.source).trans w.2

theorem reifyF {x : Family F Γ} {y : Family F Δ} (h : Along r x y) (m : Map r) :
    Along r (functional (Strict.readF x)) y := h.replaceF m (h.readF m)

end Along

end Idempotent_Ultrafilters.Higher.Lambda.Strict
