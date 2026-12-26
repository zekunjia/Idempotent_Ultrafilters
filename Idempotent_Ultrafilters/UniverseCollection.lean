module

public import Idempotent_Ultrafilters.UniverseLayers

/-! # Collection in a transitive model with replacement

First choose the least cumulative layer in which a witness appears,
rather than choosing a witness. Replacement applies to these unique
layers, whose union then bounds witnesses for the whole domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {A : V}

namespace Hierarchy

variable {P : V → V → Prop} {x X Y : V}

def Good (M : Set V) (P : V → V → Prop) (x X : V) := Layer M X ∧ P x X

def Least (M : Set V) (P : V → V → Prop) (x X : V) :=
  Good M P x X ∧ ∀ Y ∈ M, Y ∈ X → ¬Good M P x Y

theorem least_def (hp : Definable M (fun v : Env 2 => P (v 1) (v 0))) :
    Definable M (fun v : Env 2 => Least M P (v 1) (v 0)) := by
  have good : Definable M (fun v : Env 2 => Good M P (v 1) (v 0)) :=
    (layer_def (first M 1)).and hp
  unfold Least
  apply good.and
  apply allValue
  have g := good.reindex (Fin.cons (0 : Fin 3) (fun _ : Fin 1 => 2))
  exact ((first M 2).mem (first M 1).weaken).imp g.neg

theorem exists_least (hx : Good M P x X) :
    ∃ Y, Least M P x Y := by
  induction X using ZFSet.inductionOn with
  | h X ih =>
    by_cases he : ∃ Y ∈ X, Good M P x Y
    · obtain ⟨Y,hy,hg⟩ := he
      exact ih Y hy hg
    · exact ⟨X,hx,fun Y _ hy hg => he ⟨Y,hy,hg⟩⟩

theorem Least.unique (h : TransitiveZF M) (hx : Least M P x X) (hy : Least M P x Y) :
    X = Y := by
  rcases hx.1.1.compare hy.1.1 h with he|he|he
  · exact (hy.2 X (hx.1.1.mem h) he hx.1).elim
  · exact he
  · exact (hx.2 Y (hy.1.1.mem h) he hy.1).elim

/-- Replacement for least layers. The input property need not be
monotone in the layer. -/
theorem least_layers (h : TransitiveZF M)
    (hp : Definable M (fun v : Env 2 => P (v 1) (v 0)))
    (ha : A ∈ M) (he : ∀ x ∈ A, ∃ X, Good M P x X) :
    ∃ F ∈ M, (∀ X ∈ F, Layer M X) ∧ ∀ x ∈ A, ∃ X ∈ F, P x X := by
  have hu (x) (hx : x ∈ A) : ∃! X, X ∈ M ∧ Least M P x X := by
    obtain ⟨Y,hy⟩ := he x hx
    obtain ⟨X,hx'⟩ := exists_least hy
    exact ⟨X,⟨hx'.1.1.mem h,hx'⟩,fun _ hz => Least.unique h hz.2 hx'⟩
  obtain ⟨F,hf,hF⟩ := (least_def hp).replace h ha hu
  refine ⟨F,hf,?_,?_⟩
  · intro X hx
    obtain ⟨_,x,_,hx⟩ := (hF X).mp hx
    exact hx.1.1
  · intro x hx
    obtain ⟨X,⟨hm,hx'⟩,_⟩ := hu x hx
    exact ⟨X,(hF X).mpr ⟨hm,x,hx,hx'⟩,hx'.1.2⟩

/-- Every set of the model lies in a certified layer. At the induction
step, first collect the least layers containing each member. -/
theorem bounded (h : TransitiveZF M) (ha : A ∈ M) :
    ∃ X, Layer M X ∧ A ∈ X := by
  induction A using ZFSet.inductionOn with
  | h A ih =>
    have hp : Definable M (fun v : Env 2 => v 1 ∈ v 0) :=
      (Term.var M 1).mem (Term.var M 0)
    obtain ⟨F,hf,hl,hc⟩ := least_layers h (P := fun x Y => x ∈ Y) hp ha
      (fun x hx => ih x hx (h.transitive ha hx))
    obtain ⟨X,hx,he⟩ := step h hf hl
    exact ⟨X,hx,(he A).mpr ⟨ha,fun x hxa => ZFSet.mem_sUnion.mpr (hc x hxa)⟩⟩

end Hierarchy

/-- Collection follows from the internal separation and replacement
schemes, with no choice or external bound on the ranks of witnesses. -/
theorem collect (h : TransitiveZF M) {R : V → V → Prop}
    (hr : Definable M (fun v : Env 2 => R (v 1) (v 0)))
    (ha : A ∈ M) (he : ∀ x ∈ A, ∃ y ∈ M, R x y) :
    ∃ B ∈ M, ∀ x ∈ A, ∃ y ∈ B, R x y := by
  let P (x X : V) := ∃ y ∈ M, y ∈ X ∧ R x y
  have hp : Definable M (fun v : Env 2 => P (v 1) (v 0)) := by
    unfold P
    apply Hierarchy.exValue
    exact ((first M 2).mem (first M 1).weaken).and
      (hr.reindex (Fin.cons (0 : Fin 3) (fun _ : Fin 1 => 2)))
  have hg (x) (hx : x ∈ A) : ∃ X, Hierarchy.Good M P x X := by
    obtain ⟨y,hy,hrxy⟩ := he x hx
    obtain ⟨X,hl,hyx⟩ := Hierarchy.bounded h hy
    exact ⟨X,hl,y,hy,hyx,hrxy⟩
  obtain ⟨F,hf,_,hc⟩ := Hierarchy.least_layers h hp ha hg
  refine ⟨_,h.unions F hf,?_⟩
  intro x hx
  obtain ⟨X,hX,y,_,hy,hrxy⟩ := hc x hx
  exact ⟨y,ZFSet.mem_sUnion.mpr ⟨X,hX,hy⟩,hrxy⟩

end Idempotent_Ultrafilters.Universe
