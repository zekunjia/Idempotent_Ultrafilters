module

public import Idempotent_Ultrafilters.LevelCollapse
public import Idempotent_Ultrafilters.LevelFormula

/-!
# Witness closure and elementary transitive collapse

Parameters need not all be in the quantifier domain. It is enough
that the substructure contain them and supply witnesses from the
domain for the existential tests in question.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Universe

def WitnessClosed (S D : Set V) :=
  ∀ φ : Form, ∀ a : List V, (∀ x ∈ a, x ∈ S) →
    (∃ y ∈ D, φ.Holds D Eq (· ∈ ·) (y :: a)) →
      ∃ y ∈ S ∩ D, φ.Holds D Eq (· ∈ ·) (y :: a)

variable {S D : Set V}

theorem Form.holds_inter (hc : WitnessClosed S D) (φ : Form) (a : List V)
    (ha : ∀ x ∈ a, x ∈ S) :
    φ.Holds D Eq (· ∈ ·) a ↔ φ.Holds (S ∩ D) Eq (· ∈ ·) a := by
  induction φ generalizing a with
  | eq _ _ | mem _ _ => exact Iff.rfl
  | neg φ ih => exact not_congr (ih a ha)
  | conj φ ψ ih jh => exact and_congr (ih a ha) (jh a ha)
  | ex φ ih =>
    have cons (y) (hy : y ∈ S ∩ D) : ∀ x ∈ y :: a, x ∈ S := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy.1
      · exact ha _ hx
    rw [Holds,Holds]
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := hc φ a ha h
      exact ⟨y,hy,(ih _ (cons y hy)).mp he⟩
    · rintro ⟨y,hy,he⟩
      exact ⟨y,hy.2,(ih _ (cons y hy)).mpr he⟩

theorem Form.holds_collapse (hc : WitnessClosed S D) (hs : Separating S)
    (φ : Form) (a : List V) (ha : ∀ x ∈ a, x ∈ S) :
    φ.Holds D Eq (· ∈ ·) a ↔
      φ.Holds (collapse S '' (S ∩ D)) Eq (· ∈ ·) (a.map (collapse S)) := by
  apply (φ.holds_inter hc a ha).trans
  exact holds_map_within (collapse S) rfl Set.inter_subset_left
    (fun _ hx _ hy => ⟨congrArg _,collapse_inj hs hx hy⟩)
    (fun _ hx _ _ => (collapse_mem hs hx).symm) φ a ha

/-- Transitivity of the surrounding domain supplies a separating
witness, and closure brings one such witness into the substructure. -/
theorem WitnessClosed.separating (hc : WitnessClosed S D) (sub : S ⊆ D)
    (tr : ∀ x ∈ D, ∀ y ∈ x, y ∈ D) : Separating S := by
  let φ : Form := .conj (.mem 0 1) (.neg (.mem 0 2))
  have eval (x y z : V) : φ.Holds D Eq (· ∈ ·) [z,x,y] ↔ z ∈ x ∧ z ∉ y := by
    simp [φ,Form.Holds]
  have one (x y : V) (hx : x ∈ S) (hy : y ∈ S) (z : V) (hz : z ∈ x) (ne : z ∉ y) :
      ∃ u ∈ S, u ∈ x ∧ u ∉ y := by
    have mem : ∀ u ∈ [x,y], u ∈ S := by
      intro u hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl
      · exact hx
      · exact hy
    obtain ⟨u,hu,e⟩ := hc φ [x,y] mem ⟨z,tr x (sub hx) z hz,(eval x y z).mpr ⟨hz,ne⟩⟩
    exact ⟨u,hu.1,(eval _ _ _).mp e⟩
  intro x hx y hy ne
  by_contra hn
  apply ne
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    by_contra he
    obtain ⟨u,hu,ux,uy⟩ := one x y hx hy z hz he
    exact hn ⟨u,hu,fun e => uy (e.mp ux)⟩
  · intro hz
    by_contra he
    obtain ⟨u,hu,uy,ux⟩ := one y x hy hx z hz he
    exact hn ⟨u,hu,fun e => ux (e.mpr uy)⟩

end Idempotent_Ultrafilters.Constructible
