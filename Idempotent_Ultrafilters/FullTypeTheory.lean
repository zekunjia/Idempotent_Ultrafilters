module

public import Idempotent_Ultrafilters.FullTypeHistoryScheme
public import Idempotent_Ultrafilters.LambdaArRows
public import Idempotent_Ultrafilters.LambdaSKCompiler

/-! # Comprehension and dependent choice as axiom schemes in the combinatory calculus -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}


def Clean (s : Subst Γ Δ) := ∀ t (i : Var Γ t), (s i).Unindexed

theorem Clean.lift {s : Subst Γ Δ} (d : Clean s) (σ : Ty) :
    Clean (Subst.lift (τ := σ) s) := by
  intro t i
  cases i with
  | zero => trivial
  | succ i => exact ((s i).unindexed_rename Var.succ).mpr (d _ i)

theorem term_clean {s : Subst Γ Δ} (d : Clean s) {x : Expr Γ σ} (a : x.Unindexed) :
    (x.subst s).Unindexed := by
  induction x generalizing Δ with
  | var i => exact d _ i
  | zero => trivial
  | prim | bin => exact False.elim a
  | succ _ ih => exact ih d a
  | app _ _ ih jh => exact ⟨ih d a.1,jh d a.2⟩
  | lam _ ih => exact ih (d.lift _) a
  | recursor _ _ _ ih jh kh => exact ⟨ih d a.1,jh d a.2.1,kh d a.2.2⟩

theorem subst_clean {s : Subst Γ Δ} (d : Clean s) {p : Form Γ} (a : p.Unindexed) :
    (p.subst s).Unindexed := by
  induction p generalizing Δ with
  | eq x y => exact ⟨term_clean d a.1,term_clean d a.2⟩
  | bot => trivial
  | imp _ _ ih jh | and _ _ ih jh => exact ⟨ih d a.1,jh d a.2⟩
  | all _ _ ih | ex _ _ ih => exact ih (d.lift _) a

theorem equal_clean {x y : Expr Γ σ} (a : x.Unindexed) (b : y.Unindexed) :
    (Equal σ x y).Unindexed := by
  induction σ generalizing Γ with
  | N => exact ⟨a,b⟩
  | arr σ τ _ ih =>
    rw [Equal,Form.Unindexed]
    exact ih ⟨(x.unindexed_rename Var.succ).mpr a,trivial⟩
      ⟨(y.unindexed_rename Var.succ).mpr b,trivial⟩

theorem comprehension_clean {p : Form (σ::Γ)} (a : p.Unindexed) :
    (comprehension σ p).Unindexed := by
  have b : Clean (keepInput (Γ := Γ) σ) := by
    intro t i
    cases i <;> trivial
  have c := subst_clean b a
  exact ⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,c⟩,c,⟨trivial,trivial⟩,trivial⟩

theorem dc_clean {p : Form (σ::σ::Γ)} (a : p.Unindexed) :
    (dc σ p).Unindexed := by
  have b : Clean (dcStep (Γ := Γ) σ) := by
    intro t i
    match i with
    | .zero | .succ .zero => exact ⟨trivial,trivial⟩
    | .succ (.succ _) => trivial
  refine ⟨a,?_,subst_clean b a⟩
  exact equal_clean ⟨trivial,trivial⟩ trivial

theorem history_clean {p : Form (σ::(N ⇒ₜ σ)::N::Γ)} (a : p.Unindexed) :
    (historyDC σ p).Unindexed := by
  have b : Clean (usePast (Γ := Γ) σ) := by
    intro t i
    match i with
    | .zero | .succ .zero | .succ (.succ _) => trivial
  have c : Clean (usePath (Γ := Γ) σ) := by
    intro t i
    match i with
    | .zero => exact ⟨trivial,trivial⟩
    | .succ .zero | .succ (.succ .zero) | .succ (.succ (.succ _)) => trivial
  refine ⟨⟨?_,subst_clean b a⟩,subst_clean c a⟩
  refine ⟨?_,equal_clean ⟨trivial,trivial⟩ ⟨trivial,trivial⟩⟩
  simp only [CoreSearch.add,CoreSearch.inc,Form.Unindexed,Higher.Lambda.Term.Unindexed,true_and]

theorem close_clean {p : Form Γ} (a : p.Unindexed) :
    (Henkin.close p).Unindexed := by
  induction Γ with
  | nil => exact a
  | cons t _ ih => exact ih (p := .all t p) a

theorem sat_close {p : Form Γ} (a : ∀ ρ, Valid M ρ → sat M p ρ) :
    sat M (Henkin.close p) nil := by
  induction Γ with
  | nil => exact a _ (valid_nil M)
  | cons t _ ih => exact ih (p := .all t p) fun ρ r x hx => a _ (r.push hx)

theorem sat_translate (h : TransitiveZF M) {p : Form []} (a : p.Unindexed) :
    sat M (SK.translate p) nil ↔ sat M p nil :=
  (sat_iff M _ _ nil).mp (sound h (SK.converted a) (valid_nil M)
    (fun _ hp => (List.not_mem_nil hp).elim))

/-- Arbitrary formula matrices and all finite lists of parameters. The
unindexed condition excludes indexed primitive-recursive symbols, not
quantifiers or higher-type variables. -/
inductive Scheme : Form [] → Prop where
  | comp {Γ : Ctx} (σ : Ty) (p : Form (σ::Γ)) (a : p.Unindexed) :
      Scheme (SK.translate (Henkin.close (comprehension σ p)))
  | choice {Γ : Ctx} (σ : Ty) (p : Form (σ::σ::Γ)) (a : p.Unindexed) :
      Scheme (SK.translate (Henkin.close (dc σ p)))
  | history {Γ : Ctx} (σ : Ty) (p : Form (σ::(N ⇒ₜ σ)::N::Γ)) (a : p.Unindexed) :
      Scheme (SK.translate (Henkin.close (historyDC σ p)))

/-- Provability using any finite list of closed instances and the ordinary
all-finite-type combinatory rules, including numerical quantifier-free choice. -/
def Provable (p : Form []) :=
  ∃ H : List (Form []), (∀ q ∈ H, Scheme q) ∧ SK.Derive H (SK.translate p)

theorem Scheme.sat (h : TransitiveZF M) (hd : DependentChoice M) {p : Form []}
    (a : Scheme p) : FullType.sat M p nil := by
  cases a with
  | comp _ p e =>
    exact (sat_translate h (close_clean (comprehension_clean e))).mpr
      (sat_close fun _ r => sat_comprehension h r p)
  | choice _ p e =>
    exact (sat_translate h (close_clean (dc_clean e))).mpr
      (sat_close fun _ r => sat_dc h hd r p)
  | history _ p e =>
    exact (sat_translate h (close_clean (history_clean e))).mpr
      (sat_close fun _ r => sat_historyDC h hd r p)

theorem Provable.sound (h : TransitiveZF M) (hd : DependentChoice M) {p : Form []}
    (a : p.Unindexed) (d : Provable p) : sat M p nil := by
  obtain ⟨H,e,b⟩ := d
  exact (sat_translate h a).mp (FullType.sound h b.toBare (valid_nil M)
    (fun _ m => (e _ m).sat h hd))

end

end Idempotent_Ultrafilters.Universe.FullType
