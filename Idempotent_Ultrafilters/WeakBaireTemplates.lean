module

public import Idempotent_Ultrafilters.WeakBaireOperation

/-! # The initial word relation and the three output templates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

open Scope (Turn)

variable {C : Frame false} [Graphs C]

theorem seed_turn : Turn C (source C) (fun B _ => Op.initial C (seed B)) := by
  have r := DefFn.right C
  have j := (primrec C mixPr).comp (r.comp (.left C))
  have tag := ((DefFn.left C).comp j).eq (.zero C)
  have i := r.comp j
  exact ((Turn.pure tag).and (.probe i)).or
    ((Turn.pure tag).neg.and (.pure ((i.lt ((primrec C Word.length_pr).comp r)).and
      ((binary r i Word.bit_pr).eq (.zero C)))))

theorem demand_turn : Turn C (source C)
    (fun _ Y z => demand C Y (C.left z) (C.right z)) := by
  have l := DefFn.left C
  have r := DefFn.right C
  exact (Turn.pure (l.lt ((primrec C Word.length_pr).comp r))).and
    ((present_update C).templates (r.comp l) r).2

theorem plus_turn : Turn C (source C)
    (fun _ Y z => plus C Y (C.left z) (C.right z)) := by
  have l := DefFn.left C
  have r := DefFn.right C
  exact .prev ((cell_fn (l.comp l) (r.comp l)).pair r)

theorem minus_turn : Turn C (source C)
    (fun _ Y z => C.Avoid (plus C Y (C.left z)) (C.right z)) := by
  have l := DefFn.left C
  have r := DefFn.right C
  have i := l.comp l
  unfold Avoid
  apply Turn.all
  exact (Turn.pure ((binary (r.comp l) r Word.extendsB_pr).eq (.zero C))).imp
    (Turn.prev ((cell_fn (l.comp i) (r.comp i)).pair r)).neg

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
