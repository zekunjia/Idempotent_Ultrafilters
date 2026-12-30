module

public import Idempotent_Ultrafilters.WeakGraphCore
public import Mathlib.Tactic.Ring

/-! # Congruences and an explicit inverse for arithmetic progressions

No quotient operation is needed. Congruence is a relation expressed in
the language of semirings, with two existential witnesses.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

variable {A : Type} {M : Model A} (h : M.Arithmetic)
include h

theorem times_assoc (x y z : A) :
    M.times (M.times x y) z = M.times x (M.times y z) := by
  refine h.induct (P := fun i => M.times (M.times x y) i = M.times x (M.times y i))
    (((Computed.const _).times .id).eq ((Computed.const _).times
      ((Computed.const _).times .id))) ?_ ?_ z
  · simp
  intro i e
  rw [M.times_succ, M.times_succ, h.times_plus, e]

@[instance_reducible] def algebra : CommSemiring A where
  zero := M.zero
  one := M.one
  add := M.plus
  mul := M.times
  zero_add := h.zero_plus
  add_zero := M.plus_zero
  add_comm := h.plus_comm
  add_assoc := h.plus_assoc
  nsmul := fun n x => Nat.rec (motive := fun _ => A) M.zero (fun _ z => M.plus z x) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  mul_assoc := h.times_assoc
  mul_comm := h.times_comm
  mul_zero := M.times_zero
  zero_mul := h.zero_times
  one_mul x := by
    change M.times M.one x = x
    rw [h.times_comm,one,M.times_succ,M.times_zero,h.zero_plus]
  mul_one x := by
    change M.times x M.one = x
    rw [one,M.times_succ,M.times_zero,h.zero_plus]
  left_distrib := h.times_plus
  right_distrib x y z := by
    change M.times (M.plus x y) z = M.plus (M.times x z) (M.times y z)
    rw [h.times_comm,h.times_plus,h.times_comm x,h.times_comm y]

end Idempotent_Ultrafilters.Higher.PRCode.Model.Arithmetic

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {A : Type} [CommSemiring A]

def Balance (m a b : A) := ∃ u v, a + m * u = b + m * v

namespace Balance

variable {m a b c d : A}

theorem refl (m a : A) : Balance m a a := ⟨0,0,rfl⟩

theorem symm (e : Balance m a b) : Balance m b a := by
  obtain ⟨u,v,h⟩ := e
  exact ⟨v,u,h.symm⟩

theorem trans (e : Balance m a b) (f : Balance m b c) : Balance m a c := by
  obtain ⟨u,v,h⟩ := e
  obtain ⟨s,t,k⟩ := f
  refine ⟨u+s,t+v,?_⟩
  rw [mul_add,← add_assoc,h,mul_add,← add_assoc,← k]
  ring

theorem add (e : Balance m a b) (f : Balance m c d) : Balance m (a+c) (b+d) := by
  obtain ⟨u,v,h⟩ := e
  obtain ⟨s,t,k⟩ := f
  exact ⟨u+s,v+t,by
    rw [mul_add,mul_add,add_add_add_comm a,add_add_add_comm b,h,k]⟩

theorem times (e : Balance m a b) (c : A) : Balance m (a*c) (b*c) := by
  obtain ⟨u,v,h⟩ := e
  exact ⟨u*c,v*c,by rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul,h]⟩

theorem mul (e : Balance m a b) (f : Balance m c d) : Balance m (a*c) (b*d) := by
  apply (e.times c).trans
  rw [mul_comm b,mul_comm b]
  exact f.times _

theorem inverse (i j k b v : A) (h : i + k = j) (t : k * v = b) :
    ∃ u, Balance (j*b+1) ((i*b+1)*u) 1 := by
  let u := j*j*v*(j*b)
  refine ⟨u,(j*b)*(j*b)+1,u+j*b,?_⟩
  unfold u
  rw [← h,← t]
  ring

theorem install (x y w : A) (e : Balance (w+1) a 1) :
    Balance (w+1) (x + a * (y+w*x)) y := by
  apply ((refl (w+1) x).add (e.times _)).trans
  exact ⟨0,x,by ring⟩

end Balance
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
