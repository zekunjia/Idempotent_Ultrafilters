module

public import Idempotent_Ultrafilters.MassCylinder
public import Idempotent_Ultrafilters.MassPull

/-! # Inverse images of cylinder events from finite coordinate dependence -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {J F : V} {f : V → V}

/-- Any finite list of cylinders has a common finite support. No
internal enumeration of the list or choice of its supports is required. -/
theorem common_support {B : V → V} (fin : FiniteV F)
    (mem : ∀ a ∈ F, B a ∈ cylinder M J) :
    ∃ G, G ⊆ J ∧ FiniteV G ∧ ∀ a ∈ F, Depends (internalPower M J) G (B a) := by
  suffices aux : ∀ D : Set V, D.Finite → (∀ a ∈ D, B a ∈ cylinder M J) →
      ∃ G, G ⊆ J ∧ FiniteV G ∧ ∀ a ∈ D, Depends (internalPower M J) G (B a) from
    aux _ fin mem
  intro D fd
  induction D, fd using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨∅,ZFSet.empty_subset _,FiniteV.empty,fun _ e => e.elim⟩
  | @insert a D _ _ ih =>
    intro e
    obtain ⟨G,sg,fg,dg⟩ := ih (fun b hb => e b (Or.inr hb))
    obtain ⟨_,_,H,sh,fh,dh⟩ := mem_cylinder.mp (e a (Or.inl rfl))
    refine ⟨G ∪ H,fun _ hz => (ZFSet.mem_union.mp hz).elim (fun m => sg m) (fun m => sh m),
      fg.union fh,?_⟩
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl|hb
    · exact dh.mono fun _ m => ZFSet.mem_union.mpr (Or.inr m)
    · exact (dg b hb).mono fun _ m => ZFSet.mem_union.mpr (Or.inl m)

/-- To preserve all cylinders it suffices to check the pullbacks of the
coordinate events. -/
theorem inverse_cylinder (h : TransitiveZF M) (mj : J ∈ M) (hf : Endomap M f)
    (into : ∀ x ∈ internalPower M J, f x ∈ internalPower M J)
    (bits : ∀ a ∈ J, inverse (internalPower M J) f (bit M J a) ∈ cylinder M J) :
    ∀ A ∈ cylinder M J, inverse (internalPower M J) f A ∈ cylinder M J := by
  intro A ha
  obtain ⟨ma,_,D,sd,fd,dd⟩ := mem_cylinder.mp ha
  obtain ⟨G,sg,fg,dg⟩ := common_support (B := fun a => inverse (internalPower M J) f (bit M J a))
    fd (fun a ea => bits a (sd ea))
  have m := Endomap.closed (inverse_internal h (internalPower_mem h mj) hf) ma
  refine mem_cylinder.mpr ⟨m,fun _ e => (mem_inverse.mp e).1,G,sg,fg,?_⟩
  intro x hx y hy eq
  rw [mem_inverse,mem_inverse,and_iff_right hx,and_iff_right hy]
  apply dd _ (into x hx) _ (into y hy)
  ext a
  rw [ZFSet.mem_inter,ZFSet.mem_inter]
  apply and_congr_left
  intro ea
  simpa only [mem_inverse,mem_bit,and_iff_right hx,and_iff_right hy,and_iff_right (into x hx),
    and_iff_right (into y hy)] using dg a ea x hx y hy eq

/-- A single input bit per output bit is enough, even when the choice
of the input coordinate is not given by an internal function. -/
theorem inverse_cylinder_single (h : TransitiveZF M) (mj : J ∈ M) (hf : Endomap M f)
    (into : ∀ x ∈ internalPower M J, f x ∈ internalPower M J)
    (single : ∀ a ∈ J, ∃ b ∈ J, ∀ x ∈ internalPower M J, ∀ y ∈ internalPower M J,
      (b ∈ x ↔ b ∈ y) → (a ∈ f x ↔ a ∈ f y)) :
    ∀ A ∈ cylinder M J, inverse (internalPower M J) f A ∈ cylinder M J := by
  apply inverse_cylinder h mj hf into
  intro a ea
  obtain ⟨b,eb,key⟩ := single a ea
  obtain ⟨_,_,G,sg,fg,dg⟩ := mem_cylinder.mp (bit_mem h mj eb)
  have m := Endomap.closed (inverse_internal h (internalPower_mem h mj) hf)
    (mem_cylinder.mp (bit_mem h mj ea)).1
  refine mem_cylinder.mpr ⟨m,fun _ e => (mem_inverse.mp e).1,G,sg,fg,?_⟩
  intro x hx y hy eq
  simp only [mem_inverse,mem_bit,and_iff_right hx,and_iff_right hy,and_iff_right (into x hx),
    and_iff_right (into y hy)]
  apply key x hx y hy
  simpa only [mem_bit,and_iff_right hx,and_iff_right hy] using dg x hx y hy eq

end Idempotent_Ultrafilters.Universe.Mass
