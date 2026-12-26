module

public import Idempotent_Ultrafilters.FcTrackedTruth
public import Idempotent_Ultrafilters.FcElementaryFinite

/-! # A uniform closed comprehension and induction scheme with parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Henkin SmallSearch
open Lambda.Henkin.Tables

def universal : {Γ : Ctx} → Form Γ → Form []
  | [], p => p
  | t::_, p => universal (.all t p)

abbrev Grounded (Γ : Ctx) := ∀ {t}, Var Γ t → Ground t

theorem holds_universal {C : Chain .elementary} (p : Form Γ) (g : Grounded Γ)
    (a : ∀ e : Assignment C.tower Γ, C.Holds e p) :
    C.Holds C.emptyAssignment (universal p) := by
  induction Γ with
  | nil => exact a _
  | cons t _ ih =>
    let _ : Ground t := g .here
    apply ih (.all t p) (fun v => g v.there)
    exact fun _ => Chain.holds_all.mpr fun _ => a _

def scheme (p : Form (N::Γ)) : Form [] :=
  universal (.and (comprehension p) (inductionScheme p))

theorem scheme_of_tests (g : Grounded Γ) {p : Form (N::Γ)} (h : Elementary p) :
    BasicProof [fcBase,fcSyntax,truthSets] (scheme p) := by
  apply complete_finite
  intro C d laws a
  apply holds_universal _ g
  intro e
  exact Chain.holds_and.mpr (d.arithmetic (a truthSets (by simp)) e h)

theorem scheme_of_derivations {H : List (Form [])} (b : BasicProof H fcBase)
    (s : BasicProof H fcSyntax) (g : Grounded Γ) {p : Form (N::Γ)} (h : Elementary p) :
    BasicProof (truthSets :: H) (scheme p) := by
  have a : BasicProof [truthSets] (.imp fcSyntax (.imp fcBase (scheme p))) :=
    .intro (.intro (scheme_of_tests g h))
  exact .mp (.mp (a.mono (by simp)) s.add) b.add

end Idempotent_Ultrafilters.Higher.Fc
