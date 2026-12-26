module

public import Idempotent_Ultrafilters.LambdaBareIter
public import Idempotent_Ultrafilters.LambdaBarePair

/-! # Coding variable-length blocks of numbers by iterated pairing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

variable [C.Selects]

namespace Chain

variable (C)

def stack (x : Elem C R) (n : C.Num) : C.Num :=
  C.loop C.zero (fun i a => C.pair (apply C x i) a) n

def block (x : Elem C R) (n : C.Num) : C.Num := C.pair n (C.stack x n)

def cell (p i : C.Num) : C.Num :=
  C.fst (C.repeatOp C.snd (C.snd p) (C.gap (C.succ i) (C.fst p)))

end Chain

namespace Poly

variable {x : Args C Γ → Elem C R} {p i : Args C Γ → C.Num}

omit [C.Selects] in
theorem stack (hx : Poly C Γ x) (hi : Poly C Γ i) :
    Poly C Γ fun v => C.stack (x v) (i v) :=
  Poly.loop (f := fun v j a => C.pair (apply C (x v) j) a) (.const _)
    ((hx.wk.wk.app Poly.last.wk).pair Poly.last) hi

omit [C.Selects] in
theorem block (hx : Poly C Γ x) (hi : Poly C Γ i) :
    Poly C Γ fun v => C.block (x v) (i v) := hi.pair (hx.stack hi)

theorem cell (hp : Poly C Γ p) (hi : Poly C Γ i) :
    Poly C Γ fun v => C.cell (p v) (i v) :=
  (Poly.repeatOp (f := C.snd) Poly.last.snd hp.snd (hi.succ.gap hp.fst)).fst

end Poly

namespace Chain

variable (C)

omit [C.Selects] in
theorem stack_succ (x : Elem C R) (i : C.Num) :
    C.stack x (C.succ i) = C.pair (apply C x i) (C.stack x i) :=
  C.loop_succ _ (f := fun j a => C.pair (apply C x j) a)
    (((Poly.const _).app Poly.last.wk).pair Poly.last) _

theorem pop (x : Elem C R) (j k : C.Num) :
    C.repeatOp C.snd (C.stack x (C.plus j k)) k = C.stack x j := by
  refine Checkable.induct
    (P := fun k => C.repeatOp C.snd (C.stack x (C.plus j k)) k = C.stack x j)
    ((Poly.repeatOp (f := C.snd) Poly.last.snd
      ((Poly.const x).stack ((Poly.const j).plus Poly.last)) Poly.last).eq (.const _)) ?_ ?_ k
  · simp
  intro i h
  rw [plus_succ,stack_succ,repeat_succ_start (f := C.snd) Poly.last.snd,snd_pair,h]

@[simp] theorem size_block (x : Elem C R) (n : C.Num) : C.fst (C.block x n) = n :=
  C.fst_pair ..

theorem cell_block (x : Elem C R) {i n : C.Num} (h : C.Lt i n) :
    C.cell (C.block x n) i = apply C x i := by
  obtain ⟨k,rfl⟩ := h
  rw [cell,size_block,gap_plus,block,snd_pair,pop,stack_succ,fst_pair]

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
