module

public import Idempotent_Ultrafilters.ArithmeticBaireRealize
public import Idempotent_Ultrafilters.LambdaScheme

/-! # The one arithmetic comprehension instance used for projection -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

namespace Henkin.BaireScheme

open Chain

def searchRow : Form [N,R] :=
  .ex N (lookup (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))

def projection : Form [] := .all R (CA searchRow)

theorem row_arithmetic : Arithmetic searchRow := by
  exact .ex (.eq (.read _ (.bin _ (.var _) (.var _))) .zero)


variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool}
  (v : C.Framed idx) (e : Assignment C.tower Γ)

include v in
theorem holds_projection (g : Assignment C.tower []) :
    C.Holds g projection ↔ v.model.Projects := by
  have equiv : v.model.Projects ↔ ∀ f : v.model.Real, ∃ g : v.model.Real,
      ∀ i, v.model.read g i = v.model.zero ↔ ∃ j, v.model.column f i j :=
    ⟨fun h => h.projection,fun h => ⟨h⟩⟩
  rw [equiv,projection,holds_all,(embed_surjective C R).forall]
  apply forall_congr'
  intro f
  rw [CA,holds_ex,(embed_surjective C R).exists]
  apply exists_congr
  intro t
  rw [holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_iff,holds_eq,insertAt,holds_subst,searchRow,holds_ex,(embed_surjective C N).exists]
  apply iff_congr Iff.rfl
  apply exists_congr
  intro j
  exact v.holds_lookup _ _ _

end Henkin.BaireScheme

end Idempotent_Ultrafilters.Higher.Lambda
