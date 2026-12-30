module

public import Idempotent_Ultrafilters.WeakBetaBounds

/-! # A simultaneous solution of the remainder conditions

Maintain one solution and a multiplier. The multiplier vanishes at each
completed position and remains invertible at every unused position.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

def Partial (n b : C.Num) (f : C.Num → C.Num) (k : C.Num) :=
  d.M.Le k n → ∃ x p, (∀ i, d.M.Lt i k →
    d.Cong (d.modulus b i) x (f i) ∧ d.Cong (d.modulus b i) p d.M.zero) ∧
    ∀ i, d.M.Le k i → d.M.Lt i n →
      ∃ v, d.Cong (d.modulus b i) (d.M.times p v) d.M.one

theorem numeric_partial (n b : C.Num) {f : C.Num → C.Num} (r : C.Realizes f) :
    Numeric C [N] fun e => d.Partial n b f e.2 := by
  unfold Partial
  apply (d.le Poly.last (.const n)).imp
  apply Numeric.ex d.projects
  apply Numeric.ex d.projects
  apply Numeric.and
  · apply Numeric.all d.projects
    apply (d.lt Poly.last Poly.last.wk.wk.wk).imp
    exact (d.numeric_cong (d.poly_modulus (.const b) Poly.last) Poly.last.wk.wk
      (read r Poly.last)).and
      (d.numeric_cong (d.poly_modulus (.const b) Poly.last) Poly.last.wk (.const _))
  apply Numeric.all d.projects
  apply (d.le Poly.last.wk.wk.wk Poly.last).imp
  apply (d.lt Poly.last (.const n)).imp
  apply Numeric.ex d.projects
  exact d.numeric_cong (d.poly_modulus (.const b) Poly.last.wk)
    (d.mul Poly.last.wk.wk Poly.last) (.const _)

theorem begin_partial (n b : C.Num) (f : C.Num → C.Num) : d.Partial n b f d.M.zero := by
  let _ := d.arith.algebra
  intro _
  refine ⟨d.M.zero,d.M.one,fun _ h => (h (d.arith.zero_le _)).elim,
    fun i _ _ => ⟨d.M.one,?_⟩⟩
  change Balance (d.modulus b i) (1*1) 1
  rw [one_mul]
  exact Balance.refl ..

theorem step_partial {n b k : C.Num} (e : d.Multiple n b) (f : C.Num → C.Num)
    (a : d.Partial n b f k) : d.Partial n b f (d.M.succ k) := by
  let _ := d.arith.algebra
  intro s
  have l := (d.arith.succ_le ..).mp s
  obtain ⟨x,p,h,t⟩ := a ((d.arith.lt_iff ..).mp l).1
  obtain ⟨u,r⟩ := t k (d.arith.le_self _) l
  let w := d.M.times (d.M.succ k) b
  let z := (p*u)*(f k + w*x)
  let q := d.modulus b k
  refine ⟨x+z,p*q,?_,?_⟩
  · intro i hi
    have le := (d.arith.lt_succ_iff ..).mp hi
    by_cases m : d.M.Le k i
    · rw [d.arith.antisymm le m]
      refine ⟨Balance.install x (f k) w (a := p*u) r,?_⟩
      change Balance q (p*q) 0
      exact ⟨0,p,by ring⟩
    obtain ⟨hx,hp⟩ := h i m
    change Balance (d.modulus b i) x (f i) at hx
    change Balance (d.modulus b i) p 0 at hp
    have hz : Balance (d.modulus b i) z 0 := by
      simpa only [zero_mul] using ((hp.times u).times (f k + w*x))
    change Balance (d.modulus b i) (x + z) (f i) ∧ Balance (d.modulus b i) (p*q) 0
    exact ⟨by simpa only [add_zero] using hx.add hz,by simpa only [zero_mul] using hp.times q⟩
  · intro i hki a
    have ki := (d.arith.succ_le ..).mp hki
    obtain ⟨v,hv⟩ := t i ((d.arith.lt_iff ..).mp ki).1 a
    obtain ⟨y,hy⟩ := d.inverse_mod e ki a
    change Balance (d.modulus b i) (p*v) 1 at hv
    change Balance (d.modulus b i) (q*y) 1 at hy
    refine ⟨v*y,?_⟩
    change Balance (d.modulus b i) (p*q*(v*y)) 1
    rw [mul_mul_mul_comm]
    simpa only [one_mul] using hv.mul hy

theorem simultaneous {f : C.Num → C.Num} (r : C.Realizes f) {n b : C.Num}
    (e : d.Multiple n b) :
    ∃ x, ∀ i, d.M.Lt i n → d.Cong (d.modulus b i) x (f i) := by
  have p := d.induction (P := d.Partial n b f) (d.numeric_partial n b r)
    (d.begin_partial n b f) (fun _ => d.step_partial e f)
  obtain ⟨x,_,h,_⟩ := p n (d.arith.le_self _)
  exact ⟨x,fun i l => (h i l).1⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
