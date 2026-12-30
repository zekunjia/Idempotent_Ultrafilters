module

public import Idempotent_Ultrafilters.WeakBetaProgression

/-! # Coding initial segments of internal numerical functions

A pair of numbers records a progression and a single simultaneous
solution. Only entries inside the claimed initial segment are used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

def Entry (s i w : C.Num) :=
  d.M.Lt w (d.modulus (C.right s) i) ∧
  d.Cong (d.modulus (C.right s) i) (C.left s) w

theorem entry_test {Γ : Ctx} {s i w : Args C Γ → C.Num}
    (a : Poly C Γ s) (b : Poly C Γ i) (c : Poly C Γ w) :
    Numeric C Γ fun e => d.Entry (s e) (i e) (w e) :=
  (d.lt c (d.poly_modulus a.right b)).and
    (d.numeric_cong (d.poly_modulus a.right b) a.left c)

theorem encode {f : C.Num → C.Num} (r : C.Realizes f) (n : C.Num) :
    ∃ s, ∀ i, d.M.Le i n → d.Entry s i (f i) := by
  obtain ⟨b,t,h⟩ := d.size r (d.M.succ n)
  obtain ⟨x,e⟩ := d.simultaneous r t
  refine ⟨C.pair x b,fun i l => ?_⟩
  rw [Entry,left_pair,right_pair]
  have a := (d.arith.lt_succ_iff ..).mpr l
  exact ⟨h _ a,e _ a⟩

private theorem ordered {x y a b m : C.Num} (h : d.M.Lt x m)
    (e : d.M.plus x (d.M.times m a) = d.M.plus y (d.M.times m b))
    (t : d.M.Le a b) : x = y := by
  obtain ⟨u,rfl⟩ := (d.arith.le_iff ..).mp t
  rw [d.arith.times_plus,d.arith.plus_comm x,← d.arith.plus_assoc,
    d.arith.plus_comm y,d.arith.plus_assoc] at e
  have k := d.arith.cancel e
  by_cases q : u = d.M.zero
  · rw [k,q,d.M.times_zero,d.M.plus_zero]
  have r : d.M.Lt d.M.zero u :=
    fun g => q (d.arith.antisymm g (d.arith.zero_le _))
  have v := d.arith.times_mono ((d.arith.succ_le ..).mpr r) m
  rw [d.M.times_succ,d.M.times_zero,d.arith.zero_plus] at v
  exact (h (k.symm ▸ d.arith.trans v (d.arith.le_plus_right ..))).elim

theorem unique {s i x y : C.Num} (a : d.Entry s i x) (b : d.Entry s i y) : x = y := by
  let _ := d.arith.algebra
  let m := d.modulus (C.right s) i
  have h : Balance m (C.left s) x := a.2
  have k : Balance m (C.left s) y := b.2
  obtain ⟨r,t,e⟩ := h.symm.trans k
  rcases d.arith.total r t with l|l
  · exact d.ordered a.1 e l
  · exact (d.ordered b.1 e.symm l).symm

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
