module

public import Idempotent_Ultrafilters.WeakBaireMain
public import Idempotent_Ultrafilters.WeakModelsFc

/-! # A single selector for the three coded open families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme

open Ty Chain
open Lambda.Henkin (Frame)

variable {Γ : Ctx}

/-- Read a query at its restricted assignment; valid codes are unchanged. -/
def restricted (n : Term Γ N) : Term Γ N :=
  let l := (un _ (Primrec.fst.comp Primrec.unpair)).atNum n
  let r := (un _ (Primrec.snd.comp Primrec.unpair)).atNum n
  pair l (test₂ _ Internal.SatLang.clip_pr l r)

def request : Form [N,R,R,R,R] :=
  satisfied (.var (.there (.there (.there .here)))) (.var (.there .here)) (restricted (.var .here))

def track (f T a : Term Γ R) (k : ℕ) : Form Γ :=
  let i : Term (N::N::Γ) N := (.var (.there .here))
  let w : Term (N::N::Γ) N := (.var .here)
  let z := pair (.num k) (pair i w)
  .all N (.all N ((lookup a.wk.wk i w).iff (isZero (T.wk.wk.atNum (f.wk.wk.atNum z)))))

def tracks : Form [R,R,R,R,R,R] :=
  let a : Term [R,R,R,R,R,R] R := (.var (.there (.there .here)))
  let b : Term [R,R,R,R,R,R] R := (.var (.there .here))
  let d : Term [R,R,R,R,R,R] R := (.var .here)
  let f : Term [R,R,R,R,R,R] R := (.var (.there (.there (.there (.there (.there .here))))))
  let T : Term [R,R,R,R,R,R] R := (.var (.there (.there (.there .here))))
  (track f T a 0).and ((track f T b 1).and ((track f T d 2).and
    ((bit a).and ((bit b).and ((bit d).and
    ((upwards a).and ((upwards b).and ((upwards d).and ((dense a b).and
      ((separate a b).and ((dense d d).and (sound request))))))))))))

def selection : Form [] :=
  .ex R (.all R (.all R (.imp (satisfies (.var (.there .here)) (.var .here))
    (.ex R (.ex R (.ex R tracks))))))

variable {C : Chain .elementary} (v : C.Framed false)
    [v.model.DomainLaws] {e : Assignment C.tower Γ}

theorem holds_restricted (B X : Term Γ R) (i : Term Γ N) :
    C.Holds e (satisfied B X (restricted i)) ↔
      Frame.asserts (C := v.model) (C.val e B) (C.val e i) (C.val e X) := by
  let n := C.val e i
  let p := v.model.left n
  let s := v.model.right n
  have eq : C.val e (restricted i) = v.model.pair p (v.model.trim p s) := rfl
  rw [v.holds_satisfied,eq]
  · simp only [Frame.asserts,Frame.satAt,Frame.left_pair,Frame.right_pair,Frame.trim_self]
    rfl
  rw [eq]
  simp only [Frame.Valid,Frame.left_pair,Frame.right_pair,Frame.trim_self]

omit [v.model.DomainLaws] in
theorem holds_track (f T a : Term Γ R) (k : ℕ) :
    C.Holds e (track f T a k) ↔ ∀ i w, v.model.column (C.val e a) i w ↔
      v.model.read (C.val e T) (v.model.read (C.val e f)
        (v.model.pair (v.model.numeral k) (v.model.pair i w))) = v.model.zero := by
  rw [track,holds_all,v.numbers.forall]
  apply forall_congr'
  intro i
  rw [holds_all,v.numbers.forall]
  apply forall_congr'
  intro w
  simp only [holds_iff,v.holds_lookup,holds_isZero, v.val_atNum,val_wk,v.val_pair,v.val_satNum]
  rfl

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme
