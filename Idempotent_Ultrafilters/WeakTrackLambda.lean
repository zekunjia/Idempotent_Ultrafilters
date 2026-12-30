module

public import Idempotent_Ultrafilters.WeakBaireMain
public import Idempotent_Ultrafilters.WeakModelsLambda

/-! # A single selector for the three coded open families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.BaireScheme

open Chain

variable {Γ : Ctx}

/-- Read a query at its restricted assignment; valid codes are unchanged. -/
def restricted (n : Term Γ N) : Term Γ N :=
  let l : Term Γ N := .app (.prim (Primrec.fst.comp Primrec.unpair)) n
  let r : Term Γ N := .app (.prim (Primrec.snd.comp Primrec.unpair)) n
  pair l (.app (.app (.bin Internal.SatLang.clip_pr) l) r)

def request : Form [N,R,R,R,R] :=
  satisfied (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)) (restricted (.var .zero))

def track (f T a : Term Γ R) (k : ℕ) : Form Γ :=
  let i : Term (N::N::Γ) N := (.var (.succ .zero))
  let w : Term (N::N::Γ) N := (.var .zero)
  let z := pair (SatSyntax.num k) (pair i w)
  .all N (.all N ((lookup a.wk.wk i w).iff (.eq (.app T.wk.wk (.app f.wk.wk z)) .zero)))

def tracks : Form [R,R,R,R,R,R] :=
  let a : Term [R,R,R,R,R,R] R := (.var (.succ (.succ .zero)))
  let b : Term [R,R,R,R,R,R] R := (.var (.succ .zero))
  let d : Term [R,R,R,R,R,R] R := (.var .zero)
  let f : Term [R,R,R,R,R,R] R := (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
  let T : Term [R,R,R,R,R,R] R := (.var (.succ (.succ (.succ .zero))))
  (track f T a 0).and ((track f T b 1).and ((track f T d 2).and
    ((isSet a).and ((isSet b).and ((isSet d).and
    ((upwards a).and ((upwards b).and ((upwards d).and ((dense a b).and
      ((separate a b).and ((dense d d).and (sound request))))))))))))

def selection : Form [] :=
  .ex R (.all R (.all R (.imp (satisfies (.var (.succ .zero)) (.var .zero))
    (.ex R (.ex R (.ex R tracks))))))

variable {C : Chain .recursion} (v : C.Framed false)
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
  rw [track,holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro i
  rw [holds_all,(embed_surjective C N).forall]
  apply forall_congr'
  intro w
  simp only [holds_iff,v.holds_lookup,holds_eq,val_app,val_zero,val_wk,v.val_pair,val_satNum]
  rfl

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.BaireScheme
