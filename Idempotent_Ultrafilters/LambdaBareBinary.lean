module

public import Idempotent_Ultrafilters.LambdaBareInstance
public import Idempotent_Ultrafilters.LambdaCoreComprehension

/-! # From zero-set comprehension to binary comprehension -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

open CoreSearch

def binaryCA (p : Form (N::Γ)) : Form Γ :=
  .ex R (.and binaryTest
    (.all N ((Form.eq (.app (.var (.succ .zero)) (.var .zero)) .zero).iff (insertAt R p))))

theorem binary_of_CA {p : Form (N::Γ)} {H : List (Form Γ)}
    (d : Bare H (CA p)) : Bare H (binaryCA p) := by
  apply (allLogic .recursion).complete
  intro M e h
  obtain ⟨x,hx⟩ := Chain.holds_ex.mp (Chain.proof (C := M) (e := e) d h)
  let g := fun i : Chain.Num M => Chain.indicator M (apply M (embed M x) i = Chain.zero M)
  have hg : Poly M [N] (fun v => g v.2) :=
    ((Poly.const (embed M x)).app Poly.last).eq (.const _)
  let y := repr M (Chain.tab M g)
  have ev (i : Chain.Num M) : apply M (embed M y) i = g i := by
    unfold y
    rw [embed_repr]
    exact Poly.eval (u := g) hg i
  apply Chain.holds_ex.mpr
  refine ⟨y,Chain.holds_and.mpr ⟨(holds_binaryTest _).mpr ?_,Chain.holds_all.mpr ?_⟩⟩
  · intro i
    change apply M (embed M y) i = _ ∨ apply M (embed M y) i = _
    rw [ev]
    exact Chain.binary_indicator M _
  intro w
  have z := Chain.holds_iff.mp (Chain.holds_all.mp hx w)
  apply Chain.holds_iff.mpr
  rw [Chain.holds_eq,Chain.val_app,Chain.val_zero,insertAt,Chain.holds_subst]
  rw [Chain.holds_eq,Chain.val_app,Chain.val_zero,insertAt,Chain.holds_subst] at z
  refine Iff.trans ?_ (z.trans ?_)
  · exact (congrArg (fun n => n = Chain.zero M) (ev (embed M w)) |>.to_iff).trans
      (Chain.indicator_zero M _)
  apply Chain.holds_congr
  intro t v
  cases v <;> rfl

theorem binary_comprehension (u : Var Γ F) {p : Form (N::Γ)} (hp : Numerical p) :
    Bare [freeness u] (binaryCA p) :=
  binary_of_CA (free_comprehension (u := u) first hp)

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
