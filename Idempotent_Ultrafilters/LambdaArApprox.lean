module

public import Idempotent_Ultrafilters.LambdaArRead
public import Idempotent_Ultrafilters.LambdaDisagreement
public import Idempotent_Ultrafilters.LambdaOpenClash

/-! # An internal disagreement for every first-order arithmetic formula -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

variable {rules : ArithmeticRules} {C : Chain rules} {idx : Bool} {w : C.Framed idx}

theorem Arithmetic.approx_in {e : Input C Γ} {p : Form Γ} (a : Arithmetic p) (hu : w.model.Projects)
    (d : ReadsIn w e) : w.model.Approx fun i X => C.Holds (e i X) p := by
  induction a with
  | eq hx hy =>
    exact ((d.term hu hx).eq (d.term hu hy) hu).congr fun _ _ _ => Chain.holds_eq.symm
  | bot =>
    have t : w.model.Approx (fun _ _ => False) :=
      Frame.Approx.fixed
        ((Frame.Numeric.zero (Frame.Poly.const w.model.zero)).neg.congr fun _ => by simp)
    exact t.congr fun _ _ _ => (iff_false_intro Chain.holds_bot).symm
  | imp _ _ ih jh =>
    exact ((ih d).imp (jh d) hu).congr fun _ _ _ => Chain.holds_imp.symm
  | and _ _ ih jh =>
    exact ((ih d).conj (jh d)).congr fun _ _ _ => Chain.holds_and.symm
  | @ex Γ p _ ih =>
    apply (Frame.Approx.ex hu
      (fun i X n => C.Holds (Assignment.cons (repr C n) (e i X)) p) (ih d.next)).congr
    exact fun _ _ _ => Chain.exists_num.symm
  | @all Γ p _ ih =>
    apply (Frame.Approx.all hu
      (fun i X n => C.Holds (Assignment.cons (repr C n) (e i X)) p) (ih d.next)).congr
    exact fun _ _ _ => Chain.all_num.symm

variable {C : Chain} {u : Elem C F}

theorem Arithmetic.approx {e : Input C Γ} {p : Form Γ} (a : Arithmetic p) (hu : C.Free u)
    (d : Varies C e) : C.frame.Approx fun i X => C.Holds (e i X) p :=
  a.approx_in hu.frameFree.toProjects d

theorem Arithmetic.disagree {p : Form (R::Γ)} (a : Arithmetic p) (w : Term Γ F) :
    Proves [] (.imp (free w) (disagreement w p)) := by
  apply complete
  intro D e _
  rw [Chain.holds_imp,holds_disagreement]
  intro hw
  have h := Chain.free_of_holds hw
  exact (a.approx h (Varies.input e)).disagree h.frameFree D.zero

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
