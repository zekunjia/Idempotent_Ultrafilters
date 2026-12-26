module

public import Idempotent_Ultrafilters.FcSatSyntax
public import Idempotent_Ultrafilters.NumericalSatProjection

/-! # The recursive numerical frame cannot carry all satisfaction tables -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Encodable Internal
open Lambda.Henkin (Carrier Frame)

/-- Projection of paired natural numbers suffices also for arbitrary
primitive codings, by restricting witnesses to valid codes. -/
theorem comprehension_from_pairs {D : Domain} (h : Truth.Primitive D)
    (p : ∀ f : D.Real, ∃ g : D.Real, ∀ i, g.val i = 0 ↔ ∃ j, f.val (Nat.pair i j) = 0) :
    Comprehension D := by
  refine ⟨h.atom,h.map,?_⟩
  intro α β _ _ P hp
  obtain ⟨f,hf⟩ := hp
  have c : Coded D (fun n : ℕ => f.val n = 0) := ⟨f,fun _ => Iff.rfl⟩
  have valid : Coded D (fun n : ℕ => n.unpair.2 ∈ Set.range (encode : β → ℕ)) :=
    h.atom (Primcodable.mem_range_encode.comp (Primrec.snd.comp Primrec.unpair))
  obtain ⟨u,hu⟩ := c.conj valid
  change ∀ n : ℕ, u.val n = 0 ↔ f.val n = 0 ∧ n.unpair.2 ∈ Set.range (encode : β → ℕ) at hu
  obtain ⟨v,hv⟩ := p u
  refine ⟨v,fun a => (hv (encode a)).trans ?_⟩
  simp only [← hf,hu,Nat.unpair_pair]
  constructor
  · rintro ⟨j,e,b,rfl⟩
    exact ⟨b,e⟩
  · rintro ⟨b,e⟩
    exact ⟨encode b,e,b,rfl⟩

def recursiveCarrier : Carrier where
  Num := ℕ
  Real := recursiveReals.Real
  Functional := recursiveReals.Functional
  read := Subtype.val
  answer u x := u x
  zero := 0
  succ := Nat.succ
  unary := fun {f} _ => f
  binary := fun {f} _ => f

theorem recursive_calc (x : ℕ → ℕ) (p : Lambda.Pure) :
    recursiveCarrier.calc x p = p.val x := by
  induction p with
  | var | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih
  | @prim f _ _ ih => exact congrArg f ih
  | @bin f _ _ _ ih jh => exact congrArg₂ f ih jh

def recursiveFrame : Frame where
  toCarrier := recursiveCarrier
  localRules := by simp
  fullRules _ p q h x := (recursive_calc x p).trans ((h x).trans (recursive_calc x q).symm)
  succ_ne_zero := Nat.succ_ne_zero
  positive _ hx := Nat.min_eq_right (Nat.pos_of_ne_zero hx)
  identity := ⟨⟨id,Computable.id⟩,fun _ => rfl⟩
  constant x := ⟨⟨fun _ => x,Computable.const (show ℕ from x)⟩,fun _ => rfl⟩
  compose a b := ⟨⟨a.val ∘ b.val,(show Computable a.val from a.property).comp b.property⟩,
    fun _ => rfl⟩
  pointwise h a := ⟨⟨_,h.to_comp.comp a.property⟩,fun _ => rfl⟩
  zip h a b := ⟨⟨_,h.to_comp.comp a.property b.property⟩,fun _ => rfl⟩
  real_induction _ hz hs := Nat.rec hz hs

theorem recursive_no_tables : ¬ recursiveFrame.SatAll :=
  fun h => recursiveReals_not_closed
    (comprehension_from_pairs Truth.recursive_primitive (recursiveFrame.project_of_sat h))

end Idempotent_Ultrafilters.Higher.Fc
