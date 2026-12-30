module

public import Idempotent_Ultrafilters.LawBorelGeneric
public import Idempotent_Ultrafilters.SampleBoardCode

/-! # Internal labels of the filter decoded from an indexed board -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Board

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S}
  (D : Board N) {g : ℕ → ℕ} {A : Set ℕ}

/-- Upward closure is computed on indices, allowing repetitions in the
enumeration. No assumption on the checked region or genericity is needed. -/
theorem decoded_labels (hb : TransitiveZF B) (hw : TransitiveZF W) (sub : B ⊆ W)
    (idx : D.Indexed W) (mg : MapCode W g) (ma : A ∈ reals W) :
    S.labels (D.decoded g A) ∈ W := by
  let U := {j | ∃ i, g i ∈ A ∧ D.p i ≤ D.p j}
  have mu : U ∈ reals W := by
    apply (realAbstraction hw (fun _ : Env 0 => fun j => ∃ i, g i ∈ A ∧ D.p i ≤ D.p j)
      ?_).closed Fin.elim0 (fun i => Fin.elim0 i)
    apply exNat hw
    have i := (first W 1).num hw
    exact (FilterTest.digit (apply_number hw (f := g) mg i) (A := fun _ => A)
      (Term.param ma)).and ((idx.coded hb hw sub).le i ((first W 0).num hw).lift)
  have eq : D.decoded g A = D.p '' U := by
    ext p
    obtain ⟨j,rfl⟩ := D.onto p
    constructor
    · exact fun hj => ⟨j,hj,rfl⟩
    · rintro ⟨k,hk,e⟩
      rw [← e]
      exact hk
  rw [eq]
  exact idx.labels_mem hw mu

theorem decoded_ext (hb : TransitiveZF B) (hw : TransitiveZF W) (sub : B ⊆ W)
    (idx : D.Indexed W) (mg : MapCode W g) (ma : A ∈ reals W) :
    S.ext (D.decoded g A) ⊆ W :=
  S.minimal hb hw sub (D.decoded_labels hb hw sub idx mg ma)

end Idempotent_Ultrafilters.Universe.Sample.Board
