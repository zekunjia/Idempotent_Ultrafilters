module

public import Idempotent_Ultrafilters.FcProgramSchemes

/-! # Finite libraries closed under the immediate instructions of every program -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open PRCode (Vocabulary)

abbrev Root := Σ n : ℕ, PRCode n
abbrev Line := Σ n : ℕ, Rule n

/-- Given an entry point, emit the complete tree of defining equations. -/
def definitions : {n : ℕ} → PRCode n → List Line
  | n, .zero => [⟨_,.zero n⟩]
  | _, .succ => [⟨_,.succ⟩]
  | _, .get i => [⟨_,.get i⟩]
  | _, .comp (m := m) p g =>
    ⟨_,.comp p g⟩ :: (definitions p ++ (List.finRange m).flatMap fun j => definitions (g j))
  | _, .prec p g =>
    ⟨_,.start p g⟩ :: ⟨_,.step p g⟩ :: (definitions p ++ definitions g)

def library (roots : List Root) := roots.flatMap fun p => definitions p.2

def intrinsic : {n : ℕ} → Rule n → Prop
  | _, .unary _ | _, .binary _ => False
  | _, _ => True

def entry : {n : ℕ} → Rule n → Root
  | n, .zero _ => ⟨n,.zero⟩
  | _, .succ => ⟨_,.succ⟩
  | _, .get i => ⟨_,.get i⟩
  | _, .comp p g => ⟨_,.comp p g⟩
  | _, .start p g | _, .step p g => ⟨_,.prec p g⟩
  | _, .unary _ | _, .binary _ => ⟨0,.zero⟩

theorem mem_definitions {n : ℕ} (r : Rule n) (d : intrinsic r) :
    (⟨n,r⟩ : Line) ∈ definitions (entry r).2 := by
  cases r <;> simp [intrinsic] at d <;> simp [entry,definitions]

inductive Head where
  | unary {f : ℕ → ℕ} (p : Primrec f)
  | binary {f : ℕ → ℕ → ℕ} (p : Primrec₂ f)

def Head.line : Head → Line
  | .unary p => ⟨_,.unary p⟩
  | .binary p => ⟨_,.binary p⟩

noncomputable def Head.program (V : Vocabulary) : Head → Root
  | .unary p => ⟨_,V.oneCode p⟩
  | .binary p => ⟨_,V.twoCode p⟩

def Allowed (heads : List Head) (q : Line) := intrinsic q.2 ∨ q ∈ heads.map Head.line

noncomputable def stock (V : Vocabulary) (heads : List Head) (extra : List Root) : List Line :=
  heads.map Head.line ++ library (extra ++ heads.map (Head.program V))

/-- Compactness picks a finite sublist; fill in entire recursive definitions,
including the programs assigned to every externally visible symbol. -/
theorem enlarge {X : Type} {equ : Line → X} {H : List X} {heads : List Head}
    (a : ∀ q ∈ H, ∃ r : Line, Allowed heads r ∧ q = equ r) (V : Vocabulary) :
    ∃ extra, H ⊆ (stock V heads extra).map equ := by
  classical
  let root (q : X) := if hq : q ∈ H then entry (a q hq).choose.2 else (⟨0,.zero⟩ : Root)
  refine ⟨H.map root,?_⟩
  intro q hq
  obtain ⟨d,e⟩ := (a q hq).choose_spec
  refine List.mem_map.mpr ⟨(a q hq).choose,?_,e.symm⟩
  apply List.mem_append.mpr
  rcases d with d|d
  · right
    exact List.mem_flatMap.mpr ⟨entry (a q hq).choose.2,
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,hq,dite_eq_left hq⟩)),mem_definitions _ d⟩
  · exact .inl d

end Idempotent_Ultrafilters.Higher.Fc.Programs
