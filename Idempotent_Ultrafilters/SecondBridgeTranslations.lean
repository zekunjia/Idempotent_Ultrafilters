module

public import Idempotent_Ultrafilters.SecondBridgeSearch
import all Idempotent_Ultrafilters.SecondSentences

/-! # Two-way index translations as a sentence of the weak calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second.Bridge

open Internal.Jump Internal.Jump.Verification PRCode Sentence

/-- Compile the signed comparison test against the whole set in slot zero. -/
def direct : Formula → Term → Form
  | .zero, z => .eq z .zero
  | .read, z => .mem z 0
  | .neg p, z => .neg (direct p z)
  | .both p q, z => .both (direct p z) (direct q z)
  | .ex p, z => .ex (direct p (Sentence.pair (shift z) (.var 0)))
  | .pre _ f p, z => direct p (.un f z)

theorem holds_direct (S : System) (v : List S.Num) (Y : Set S.Num) (p : Formula) (z : Term) :
    (direct p z).holds S v [Y] ↔ S.oracle Y p (z.eval S v) := by
  induction p generalizing v z with
  | zero | read => rfl
  | neg p ih => exact not_congr (ih _ _)
  | both p q ih jh => exact and_congr (ih _ _) (jh _ _)
  | pre _ h p ih => exact ih _ (.un h z)
  | ex p ih =>
    rw [direct, Form.holds, System.oracle]
    apply exists_congr
    intro m
    rw [ih]
    simp only [Sentence.pair,Term.eval,eval_shift]
    rfl

/-- The forward translation ignores its input; the reverse one
accepts an arbitrary input, in particular zero. Neither examines
the set parameter. -/
noncomputable def translations : Form :=
  let e := Term.var 1
  let x := Term.var 0
  let a := (accepts none (single fromDiag e) x).iff (direct step e)
  let b := (accepts none e x).iff (direct step (double toDiag e x))
  (a.both b).all.all.setAll

theorem Sound.translations_hold {S : System} {M : Model S.Num} (h : Sound S M) :
    translations.holds S [] [] := by
  simp only [translations,Form.holds_setAll,Form.holds_all,Form.holds,Form.holds_iff,
    h.holds_accepts,h.single_eval,h.double_eval,holds_direct,view,h.forward,h.reverse]
  exact fun _ _ _ _ => ⟨trivial,trivial⟩

end Idempotent_Ultrafilters.Higher.Second.Bridge
