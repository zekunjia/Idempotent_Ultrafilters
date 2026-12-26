module

public import Idempotent_Ultrafilters.LambdaOpenCode

/-! # Open approximations for numerical tests and bit queries

The common dense requirements ask for an initial segment long enough to
read each position. Bit positions and desired values can themselves depend
on an internal numerical argument.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {x y : C.Num → C.Num}

theorem Poly.reindex (a : Poly C [N] fun e => x e.2) (b : Poly C [N] fun e => y e.2) :
    Poly C [N] fun e => x (y e.2) := by
  obtain ⟨g,h⟩ := Poly.to_function (f := x) a
  exact (Poly.read g b).congr (fun e => h (y e.2))

namespace Approx

private theorem of_lengths {P : C.Num → C.Real → Prop} {O : C.Num → C.Num → Prop}
    (d : Binary C O) (up : ∀ i, C.Up (O i))
    (h : ∀ X, (∀ i, C.Hits X (fun p => C.LT i (C.len p))) → ∀ j, P j X ↔ C.Hits X (O j)) :
    C.Approx P :=
  ⟨O,fun i p => C.LT i (C.len p),d,up,Poly.last.wk.lt Poly.last.len,
    fun _ _ _ e l => l.of_le ((C.prefix_iff _ _).mp e).1,
    fun i p => ⟨_,C.extend_spec p i⟩,fun X _ => h X⟩

theorem fixed {P : C.Num → Prop} (d : Numeric C [N] fun e => P e.2) :
    C.Approx (fun i _ => P i) := by
  apply of_lengths (O := fun i _ => P i) d.wk (fun _ _ _ _ e => e)
  intro X long j
  obtain ⟨p,hp,_⟩ := long j
  exact ⟨fun e => ⟨p,hp,e⟩,fun ⟨_,_,e⟩ => e⟩

theorem read (a : Poly C [N] fun e => x e.2) (b : Poly C [N] fun e => y e.2) :
    C.Approx fun i X => C.read X (x i) = y i := by
  apply of_lengths (O := fun i p => C.LT (x i) (C.len p) ∧ C.bit p (x i) = y i)
  · exact (a.wk.lt Poly.last.len).and (Numeric.eq (Poly.last.bit a.wk) b.wk)
  · rintro i p q h ⟨l,e⟩
    obtain ⟨le,bits⟩ := (C.prefix_iff _ _).mp h
    exact ⟨l.of_le le,(bits _ l).symm.trans e⟩
  · intro X long i
    constructor
    · intro e
      obtain ⟨p,hp,l⟩ := long (x i)
      exact ⟨p,hp,l,(hp _ l).symm.trans e⟩
    · rintro ⟨p,hp,l,e⟩
      exact (hp _ l).trans e

end Approx

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
