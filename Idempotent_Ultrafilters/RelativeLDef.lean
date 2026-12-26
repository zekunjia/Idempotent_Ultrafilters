module

public import Idempotent_Ultrafilters.UniformAssignments
public import Idempotent_Ultrafilters.UniverseSetTerms
public import Idempotent_Ultrafilters.LevelHierarchy

/-! # The operation of taking all definable subsets with finite parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.RelativeL

open ForcingName Set

variable {M N : Set V}

open Bounded

variable {A Y : V}

def Defines (Y A : V) : Prop := A ∈ Constructible.definables {z | z ∈ Y}

def step (Y : V) := ZFSet.sep (Defines Y) (ZFSet.powerset Y)

theorem Defines.sub (p : Defines Y A) : A ⊆ Y := by
  obtain ⟨_,_,_,_,e⟩ := p
  exact fun x hx => ((e x).mp hx).1

@[simp] theorem mem_step : A ∈ step Y ↔ Defines Y A := by
  rw [step,ZFSet.mem_sep,ZFSet.mem_powerset]
  exact and_iff_right_of_imp Defines.sub

theorem Defines.internal (p : Defines Y A) (h : TransitiveZF M) (my : Y ∈ M) : A ∈ M := by
  obtain ⟨n,φ,a,ha,e⟩ := p
  obtain ⟨s,ms,_,tr⟩ := has_tracks h my ha
  have d := realizes_def h (Term.param my) (Term.param ((code_tag φ).mem h))
    (Term.param ms) (first M 0)
  obtain ⟨B,mb,eb⟩ := d.separate h my
  have eq : A = B := by
    ext x
    rw [e,eb]
    exact and_congr_right fun hx => (realizes_iff h my hx ha ms tr φ).symm
  rwa [eq]

/-- Coding without a truth predicate for the ambient universe. -/
def Recorded (M : Set V) (Y A : V) : Prop :=
  A ⊆ Y ∧ ∃ n : ℕ, ∃ r ∈ M, (∃ φ : Formula (n+1), Bounded.code φ = r) ∧
    ∃ s ∈ M, Assigned Y s n ∧ ∀ x ∈ Y, x ∈ A ↔ Realizes M Y r s x

theorem recorded_iff_of_complete (h : Evaluates M) (my : Y ∈ M)
    (c : ∀ n, ∀ φ : Formula n, Certified M Y (code φ)) :
    Recorded M Y A ↔ Defines Y A := by
  constructor
  · rintro ⟨sub,n,r,_,⟨φ,rfl⟩,s,ms,assigned,eq⟩
    obtain ⟨a,ha,tr⟩ := assigned_iff.mp assigned
    refine ⟨n,φ,a,ha,fun x => ?_⟩
    exact (and_iff_right_of_imp (fun hx => sub hx)).symm.trans
      (and_congr_right fun hx => (eq x hx).trans (h.realizes my hx ha ms tr φ (c _ φ)))
  · intro d
    refine ⟨d.sub,?_⟩
    obtain ⟨n,φ,a,ha,eq⟩ := d
    obtain ⟨s,ms,_,tr⟩ := h.has_tracks my ha
    refine ⟨n,_,h.syntax_mem φ,⟨φ,rfl⟩,s,ms,assigned_iff.mpr ⟨_,ha,tr⟩,?_⟩
    intro x hx
    rw [eq,Set.mem_ofPred_eq,and_iff_right hx,h.realizes my hx ha ms tr φ (c _ φ)]

theorem recorded_iff (h : TransitiveZF M) (my : Y ∈ M) :
    Recorded M Y A ↔ Defines Y A :=
  recorded_iff_of_complete (.zf h) my (fun _ => code_certified h my)

end Idempotent_Ultrafilters.Universe.RelativeL
