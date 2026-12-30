module

public import Idempotent_Ultrafilters.WeakBetaNumeric

/-! # Choosing the step size of a progression of moduli -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

def Multiple (n b : C.Num) :=
  ∀ i, d.M.Lt d.M.zero i → d.M.Le i n → ∃ a, d.M.times i a = b

theorem bound {f : C.Num → C.Num} (r : C.Realizes f) :
    ∀ n, ∃ b, ∀ i, d.M.Lt i n → d.M.Le (f i) b := by
  apply d.induction (P := fun n => ∃ b, ∀ i, d.M.Lt i n → d.M.Le (f i) b)
  · apply Numeric.ex d.projects
    apply Numeric.all d.projects
    exact (d.lt Poly.last Poly.last.wk.wk).imp (d.le (read r Poly.last) Poly.last.wk)
  · exact ⟨d.M.zero,fun i h => (h (d.arith.zero_le i)).elim⟩
  rintro n ⟨b,u⟩
  refine ⟨d.M.plus b (f n),fun i h => ?_⟩
  have a := (d.arith.lt_succ_iff _ _).mp h
  by_cases t : d.M.Le n i
  · rw [d.arith.antisymm a t]
    exact d.arith.le_plus_right ..
  exact d.arith.trans (u i t) (d.arith.le_plus ..)

theorem multiples (x : C.Num) :
    ∀ n, ∃ b, d.M.Le x b ∧ d.Multiple n b := by
  apply d.induction (P := fun n => ∃ b, d.M.Le x b ∧ d.Multiple n b)
  · apply Numeric.ex d.projects
    apply (d.le (.const x) Poly.last).and
    unfold Multiple
    apply Numeric.all d.projects
    apply (d.lt (.const _) Poly.last).imp
    apply (d.le Poly.last Poly.last.wk.wk).imp
    apply Numeric.ex d.projects
    exact Numeric.eq (d.mul Poly.last.wk Poly.last) Poly.last.wk.wk
  · exact ⟨x,d.arith.le_self _,fun _ t a => (t a).elim⟩
  rintro n ⟨b,l,t⟩
  refine ⟨d.M.times (d.M.succ n) b,d.arith.trans l ?_,fun i p a => ?_⟩
  · rw [d.arith.succ_times]
    exact d.arith.le_plus_right ..
  rcases d.arith.split a with e|rfl
  · obtain ⟨w,rfl⟩ := t i p e
    exact ⟨d.M.times w (d.M.succ n),by rw [← d.arith.times_assoc,d.arith.times_comm]⟩
  exact ⟨b,rfl⟩

theorem modulus_eq (b i : C.Num) : d.modulus b i = d.M.succ (d.M.times (d.M.succ i) b) := by
  rw [modulus,PRCode.Model.one,d.M.plus_succ,d.M.plus_zero]

theorem size {f : C.Num → C.Num} (r : C.Realizes f) (n : C.Num) :
    ∃ b, d.Multiple n b ∧ ∀ i, d.M.Lt i n → d.M.Lt (f i) (d.modulus b i) := by
  obtain ⟨x,e⟩ := d.bound r n
  obtain ⟨b,h,v⟩ := d.multiples x n
  refine ⟨b,v,fun i p => ?_⟩
  rw [d.modulus_eq,d.arith.lt_succ_iff,d.arith.succ_times]
  exact d.arith.trans (e i p) (d.arith.trans h (d.arith.le_plus_right ..))

theorem inverse_mod {b n i j : C.Num} (e : d.Multiple n b) (s : d.M.Lt i j)
    (a : d.M.Lt j n) :
    ∃ v, d.Cong (d.modulus b j) (d.M.times (d.modulus b i) v) d.M.one := by
  let _ := d.arith.algebra
  obtain ⟨k,h⟩ := (d.arith.le_iff ..).mp ((d.arith.lt_iff ..).mp s).1
  have hk : d.M.Lt d.M.zero k := by
    intro le
    rw [d.arith.antisymm le (d.arith.zero_le _),d.M.plus_zero] at h
    exact s (h ▸ d.arith.le_self _)
  have u : d.M.Le k j := h ▸ d.arith.le_plus_right _ _
  obtain ⟨v,t⟩ := e k hk (d.arith.trans u ((d.arith.lt_iff ..).mp a).1)
  have step : d.M.plus (d.M.succ i) k = d.M.succ j := by rw [d.arith.succ_plus,h]
  exact Balance.inverse (d.M.succ i) (d.M.succ j) k b v step t

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
