module

public import Idempotent_Ultrafilters.WeakGraphEntry

/-! # Initial segments of a computation as certificates for recursion -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak

variable {C : Frame false} (d : Weak C)

def Trace (a : C.Num) (g : C.Num → C.Num → C.Num) (n w s : C.Num) :=
  d.Entry s d.M.zero a ∧
    (∀ i, d.M.Lt i n → ∀ y, d.Entry s i y → d.Entry s (d.M.succ i) (g i y)) ∧
    d.Entry s n w

theorem trace_iff {f : C.Num → C.Num} {a : C.Num} {g : C.Num → C.Num → C.Num}
    (r : C.Realizes f) (z : f d.M.zero = a) (e : ∀ i, f (d.M.succ i) = g i (f i))
    (n w : C.Num) : (∃ s, d.Trace a g n w s) ↔ f n = w := by
  constructor
  · rintro ⟨s,init,step,out⟩
    have test : Numeric C [N] fun v => d.M.Le v.2 n → d.Entry s v.2 (f v.2) :=
      (d.le Poly.last (.const n)).imp (d.entry_test (.const s) Poly.last (read r Poly.last))
    have all : ∀ i, d.M.Le i n → d.Entry s i (f i) := by
      apply d.induction (P := fun i => d.M.Le i n → d.Entry s i (f i)) test
      · rw [z]
        exact fun _ => init
      intro i ih h
      have t := (d.arith.succ_le ..).mp h
      rw [e]
      exact step i t _ (ih ((d.arith.lt_iff ..).mp t).1)
    exact d.unique (all n (d.arith.le_self _)) out
  · rintro rfl
    obtain ⟨s,b⟩ := d.encode r n
    refine ⟨s,z ▸ b _ (d.arith.zero_le _),?_,b _ (d.arith.le_self _)⟩
    intro i h y a
    rw [d.unique a (b i ((d.arith.lt_iff ..).mp h).1),← e]
    exact b _ ((d.arith.succ_le ..).mpr h)

theorem def_trace {a k : C.Num → C.Num} {g : C.Num → C.Num → C.Num → C.Num}
    (initial : C.DefFn a) (index : C.DefFn k)
    (step : ∀ {f h j : C.Num → C.Num}, C.DefFn f → C.DefFn h → C.DefFn j →
      C.DefFn fun z => g (f z) (h z) (j z)) :
    C.DefPred fun z => ∃ s, d.Trace (a (C.left z)) (g (C.left z))
      (k (C.left z)) (C.right z) s := by
  apply DefPred.ex
  have l := DefFn.left C
  have r := DefFn.right C
  have z := l.comp l
  have n := index.comp z
  unfold Trace
  refine (d.def_entry r d.def_zero (initial.comp z)).and
    (DefPred.and ?_ (d.def_entry r n (r.comp l)))
  apply DefPred.all
  apply (d.def_lt r (n.comp l)).imp
  apply DefPred.all
  have s := r.comp z
  have i := r.comp l
  exact (d.def_entry s i r).imp (d.def_entry s (d.def_succ i) (step (z.comp z) i r))

theorem recursion {a k : C.Num → C.Num} {g : C.Num → C.Num → C.Num → C.Num}
    (initial : C.DefFn a) (index : C.DefFn k)
    (step : ∀ {f h j : C.Num → C.Num}, C.DefFn f → C.DefFn h → C.DefFn j →
      C.DefFn fun z => g (f z) (h z) (j z))
    (f : C.Num → C.Num → C.Num) (r : ∀ z, C.Realizes (f z))
    (b : ∀ z, f z d.M.zero = a z) (t : ∀ z i, f z (d.M.succ i) = g z i (f z i)) :
    C.DefFn (fun z => f z (k z)) := by
  obtain ⟨p,h⟩ := d.def_trace initial index step
  refine ⟨p,fun B Y z w => (h B Y _).trans ?_⟩
  simp only [left_pair,right_pair]
  exact d.trace_iff (r z) (b z) (t z) (k z) w

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Weak
