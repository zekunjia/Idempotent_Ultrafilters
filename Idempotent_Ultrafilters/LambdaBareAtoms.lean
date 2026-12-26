module

public import Idempotent_Ultrafilters.LambdaBareReject
public import Idempotent_Ultrafilters.LambdaBareRead

/-! # Reading numerical equalities by finite prefixes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace LocallyRead

variable {f g : C.Num → Elem C R → C.Num}

private def agree (C : Chain .recursion) [C.Selects] (f g : C.Num → Elem C R → C.Num)
    (i p : C.Num) := ∀ q, C.Grows p q → f i (C.line q) = g i (C.line q)

private def equalPlan (hf : LocallyRead C f) (hg : LocallyRead C g) : C.OpenPlan where
  pos := agree C f g
  req _ _ _ := True
  test := by
    intro Γ i p hi hp
    exact Checkable.all (P := fun v q => C.Grows (p v) q →
        f (i v) (C.line q) = g (i v) (C.line q))
      ((hp.wk.grows Poly.last).imp
        ((hf.poly hi.wk Poly.last.line).eq (hg.poly hi.wk Poly.last.line)))
  uniform _ _ _ := Checkable.const _
  up _ _ _ h e q d := h q (e.trans d)
  large _ _ := ⟨fun _ _ _ _ => trivial,fun p => ⟨p,C.grows_refl _,trivial⟩⟩

private theorem local_word (hf : LocallyRead C f) (i : C.Num)
    {x : Elem C R} (b : C.Binary x) :
    ∃ p, C.Fits p x ∧ ∀ q, C.Grows p q → f i x = f i (C.line q) := by
  obtain ⟨k,hk⟩ := hf.local_eq i x
  refine ⟨_,b.fits k,fun q h => hk _ ?_⟩
  intro j hj
  have l : C.Lt j (C.fst (C.block x k)) := by rw [C.size_block]; exact hj
  exact ((b.fits k) j l).symm.trans (h.fits (C.fits_line q) j l)

theorem eq (hf : LocallyRead C f) (hg : LocallyRead C g) :
    C.Covered fun i x => f i x = g i x := by
  refine ⟨equalPlan hf hg,fun i x b _ => ?_⟩
  obtain ⟨p,hp,h⟩ := local_word hf i b
  obtain ⟨q,hq,k⟩ := local_word hg i b
  have l : ∃ r, C.Fits r x ∧ C.Grows p r ∧ C.Grows q r := by
    rcases hp.compare hq with d|d
    · exact ⟨q,hq,d,C.grows_refl q⟩
    exact ⟨p,hp,C.grows_refl p,d⟩
  obtain ⟨r,hr,a,c⟩ := l
  constructor
  · intro d
    exact ⟨r,hr,fun s e => (h s (a.trans e)).symm.trans (d.trans (k s (c.trans e)))⟩
  · rintro ⟨s,hs,e⟩
    change agree C f g i s at e
    rcases hr.compare hs with j|j
    · exact (h s (a.trans j)).trans ((e s (C.grows_refl _)).trans (k s (c.trans j)).symm)
    exact (h r a).trans ((e r j).trans (k r c).symm)

end LocallyRead

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
