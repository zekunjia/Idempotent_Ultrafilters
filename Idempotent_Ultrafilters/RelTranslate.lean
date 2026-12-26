module

public import Idempotent_Ultrafilters.RelGenerated
public import Idempotent_Ultrafilters.RelProductSeq
public import Idempotent_Ultrafilters.RelProduct

/-! # Translation of all iterated limits by principal ultrafilters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Rel

open Set

variable {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

theorem Generated.translate (hg : Generated M p r) (h : TransitiveZF M) (a : ℕ) :
    Generated M p (product (reals M) (point M a) r) := by
  induction hg with
  | principal b =>
    rw [two_points h]
    exact .principal _
  | @limit r f hr hf e g ih =>
    refine .limit ((point_uf h a).product_right h hr) (hf.product_left h (point_uf h a)) ?_ ih
    intro A ha
    rw [point_product h hr a ha,e _ (shift_mem h ha a)]
    have eq : {i | shift A a ∈ f i} =
        {i | A ∈ product (reals M) (point M a) (f i)} := by
      ext i
      exact (point_product h ((g i).uf h) a ha).symm
    rw [eq]

theorem Seq.ne_const (hf : Seq M f) (h : TransitiveZF M) (hr : IsUF M r) :
    {n | f n ≠ r} ∈ reals M := compl_mem_reals h (hf.eq_mem h (Seq.const h hr.internal))

end Rel


end Idempotent_Ultrafilters.Universe
