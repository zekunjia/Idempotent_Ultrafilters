module

public import Idempotent_Ultrafilters.ArrayDecisions
public import Idempotent_Ultrafilters.RawOpenIdem
public import Idempotent_Ultrafilters.RawRepresent

/-! # A name from the positive occurrence relation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Set

variable {M : Set V} {K : V}

open Words

namespace Arrays

variable {R : Words.Family} {G : Set (Reservoir M)} {A B D : Set ℕ}

/-- Only the positive occurrence relation needs to be internally definable.
The additional dense sets in the construction of the filter need not be. -/
def Recorded (M : Set V) (R : Words.Family) : Prop :=
  Definable M fun v : Env 2 => Occurs R (mask (asReal (v 1))) true (asReal (v 0))

theorem Recorded.value (d : Recorded M R) (h : TransitiveZF M) :
    ∃ x ∈ M, ∀ G, Generic G → (reservoirSite h).value G x = family (output R G) := by
  apply represent h (Q := fun A G => vote R G (mask A))
  refine ⟨fun v c => Occurs R (mask (asReal (v 0))) true (asReal c),d,?_⟩
  intro v _ G _
  simp only [asReal_real]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,u⟩
    exact ⟨p,hp,u⟩
  · rintro ⟨p,hp,u⟩
    exact ⟨_,⟨p,hp,rfl⟩,u⟩

theorem Recorded.trace (d : Recorded M R) (h : TransitiveZF M) (dc : DependentChoice M)
    (g : Generic G) (ha : A ∈ reals M) : traceOf (output R G) A ∈ reals M := by
  obtain ⟨x,hx,val⟩ := d.value h
  have e : readFamily h x G = output R G := by
    ext C
    change real C ∈ (reservoirSite h).value G x ↔ _
    rw [val G g,mem_family]
  rw [← e]
  exact readTrace_mem h dc hx g ha

end Arrays

end Idempotent_Ultrafilters.Universe
