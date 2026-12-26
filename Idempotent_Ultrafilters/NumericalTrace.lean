module

public import Idempotent_Ultrafilters.LambdaMuxCases

/-!
# Short signed query traces in numerical frames

The trace test is evaluated at internal addresses. Its cons rule covers an
arbitrary internal tail, without a standardness assumption on its length.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Encodable Denumerable Internal.Jump Internal.Jump.Verification

theorem traceOne_pr (b : ℕ) : Primrec (fun n : ℕ => encode ([(n,b)] : Trace)) :=
  Primrec.encode.comp (Primrec.list_cons.comp (Primrec.id.pair (Primrec.const b))
    (Primrec.const []))

theorem traceTwo_pr (b d : ℕ) : Primrec₂ (fun i j : ℕ => encode ([(i,b),(j,d)] : Trace)) :=
  (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.fst.pair (Primrec.const b))
    (Primrec.list_cons.comp (Primrec.snd.pair (Primrec.const d)) (Primrec.const [])))).to₂

theorem traceCons_pr (b : ℕ) :
    Primrec₂ (fun i t : ℕ => encode ((i,b) :: ofNat Trace t)) :=
  (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.fst.pair (Primrec.const b))
    ((Primrec.ofNat Trace).comp Primrec.snd))).to₂

theorem traceLen_pr : Primrec (fun n : ℕ => (ofNat Trace n).length) :=
  Primrec.list_length.comp (Primrec.ofNat Trace)

theorem traceKey_pr : Primrec (fun n => (entry n).1) := Primrec.fst.comp entry_primrec
theorem traceBit_pr : Primrec (fun n => (entry n).2) := Primrec.snd.comp entry_primrec

variable {indexed : Bool}

section

variable (C : Frame indexed)

def traceEmpty : C.Num := C.numeral (encode ([] : Trace))
def traceOne (i : C.Num) (b : ℕ) := C.unary (traceOne_pr b) i
def traceTwo (i j : C.Num) (b d : ℕ) := C.binary (traceTwo_pr b d) i j
def traceCons (i : C.Num) (b : ℕ) (t : C.Num) := C.binary (traceCons_pr b) i t

def traceLen (t : C.Num) := C.unary traceLen_pr t
def traceKey (t k : C.Num) := C.unary traceKey_pr (C.pair t k)
def traceBit (t k : C.Num) := C.unary traceBit_pr (C.pair t k)

end

variable (C : Frame)

theorem trace_iff (Y : C.Num → Prop) (t : C.Num) :
    C.jump Y traceTest t ↔ ∀ k, C.LT k (C.traceLen t) →
      (Y (C.traceKey t k) ↔ C.traceBit t k = C.numeral 1) := by
  unfold traceTest
  rw [jump,jump,not_exists]
  refine forall_congr' fun k => ?_
  have v := Computes.var C (fun _ => C.pair t k) 0
  have hi := C.jump_test Y (C.pair t k)
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair)
      (traceLen_pr.comp (Primrec.fst.comp Primrec.unpair)))
    ((v.unary (Primrec.snd.comp Primrec.unpair)).lt
      ((v.unary (Primrec.fst.comp Primrec.unpair)).unary traceLen_pr))
  change _ ↔ C.LT (C.right (C.pair t k)) (C.traceLen (C.left (C.pair t k))) at hi
  rw [right_pair,left_pair] at hi
  have hb := C.jump_test Y (C.pair t k)
    (Primrec.eq.comp traceBit_pr (Primrec.const 1))
    ((v.unary traceBit_pr).eq (Computes.num C _ 1))
  simp only [Formula.iff',jump,hi,hb]
  unfold traceBit traceKey
  tauto

theorem trace_len_cons (i : C.Num) (b : ℕ) (t : C.Num) :
    C.traceLen (C.traceCons i b t) = C.succ (C.traceLen t) := by
  have v := Computes.var C (args2 i t)
  exact ((((v 0).binary (v 1) (traceCons_pr b)).unary traceLen_pr).eq
    ((v 1).unary traceLen_pr).succ).valid fun _ => by rw [ofNat_encode]; rfl

theorem trace_head (i : C.Num) (b : ℕ) (t : C.Num) :
    C.traceKey (C.traceCons i b t) C.zero = i ∧
      C.traceBit (C.traceCons i b t) C.zero = C.numeral b := by
  have v := Computes.var C (args2 i t)
  have z := ((v 0).binary (v 1) (traceCons_pr b)).binary (Computes.zero C _) Primrec₂.natPair
  exact (((z.unary traceKey_pr).eq (v 0)).and
    ((z.unary traceBit_pr).eq (Computes.num C _ b))).valid fun _ => by
      simp only [entry,Nat.unpair_pair,ofNat_encode]
      exact ⟨rfl,rfl⟩

theorem trace_tail (i : C.Num) (b : ℕ) (t k : C.Num) :
    C.traceKey (C.traceCons i b t) (C.succ k) = C.traceKey t k ∧
      C.traceBit (C.traceCons i b t) (C.succ k) = C.traceBit t k := by
  have v := Computes.var C (args3 i t k)
  have z := ((v 0).binary (v 1) (traceCons_pr b)).binary (v 2).succ Primrec₂.natPair
  have w := (v 1).binary (v 2) Primrec₂.natPair
  exact (((z.unary traceKey_pr).eq (w.unary traceKey_pr)).and
    ((z.unary traceBit_pr).eq (w.unary traceBit_pr))).valid fun _ => by
      simp only [entry,Nat.unpair_pair,ofNat_encode]
      exact ⟨rfl,rfl⟩

theorem trace_cons (Y : C.Num → Prop) (i : C.Num) (b : ℕ) (t : C.Num) :
    C.jump Y traceTest (C.traceCons i b t) ↔
      (Y i ↔ b = 1) ∧ C.jump Y traceTest t := by
  rw [trace_iff,trace_iff,trace_len_cons]
  have e := C.trace_head i b t
  have step (k : C.Num) : C.LT (C.succ k) (C.succ (C.traceLen t)) ↔ C.LT k (C.traceLen t) := by
    have v := Computes.var C (args2 k (C.traceLen t))
    exact (((v 0).succ.lt (v 1).succ).iff ((v 0).lt (v 1))).valid fun _ => Nat.succ_lt_succ_iff
  constructor
  · intro h
    refine ⟨?_,fun k hk => ?_⟩
    · have a := h C.zero ((C.lt_succ _).of_ge (C.zero_le _))
      rwa [e.1,e.2,C.numeral_injective.eq_iff] at a
    · have a := h _ ((step k).mpr hk)
      have u := C.trace_tail i b t k
      rwa [u.1,u.2] at a
  · rintro ⟨h,g⟩ k hk
    have v := Computes.var C (fun _ => k) 0
    have split : k = C.zero ∨ k = C.succ (C.unary Primrec.pred k) :=
      ((v.eq (Computes.zero C _)).or (v.eq (v.unary Primrec.pred).succ)).valid
        fun x => by cases x 0 <;> simp
    rcases split with rfl|a
    · rwa [e.1,e.2,C.numeral_injective.eq_iff]
    · rw [a] at hk ⊢
      have u := C.trace_tail i b t (C.unary Primrec.pred k)
      rw [u.1,u.2]
      exact g _ ((step _).mp hk)

theorem trace_empty (Y : C.Num → Prop) : C.jump Y traceTest C.traceEmpty := by
  rw [trace_iff,traceLen,traceEmpty,unary_numeral,ofNat_encode]
  exact fun k hk => (hk (C.zero_le k)).elim

theorem trace_one (Y : C.Num → Prop) (i : C.Num) (b : ℕ) :
    C.jump Y traceTest (C.traceOne i b) ↔ (Y i ↔ b = 1) := by
  have v := Computes.var C (fun _ => i) 0
  have e : C.traceOne i b = C.traceCons i b C.traceEmpty :=
    ((v.unary (traceOne_pr b)).eq
      (v.binary (Computes.num C _ (encode ([] : Trace))) (traceCons_pr b))).valid
        fun _ => by rw [ofNat_encode]
  rw [e,trace_cons,iff_true_intro (C.trace_empty Y),and_true]

theorem trace_two (Y : C.Num → Prop) (i j : C.Num) (b d : ℕ) :
    C.jump Y traceTest (C.traceTwo i j b d) ↔ (Y i ↔ b = 1) ∧ (Y j ↔ d = 1) := by
  have v := Computes.var C (args2 i j)
  have e : C.traceTwo i j b d = C.traceCons i b (C.traceOne j d) :=
    (((v 0).binary (v 1) (traceTwo_pr b d)).eq
      ((v 0).binary ((v 1).unary (traceOne_pr d)) (traceCons_pr b))).valid
        fun _ => by rw [ofNat_encode]
  rw [e,trace_cons,trace_one]

/- The bounded language treats the two primitive indicators appearing
in the trace verifier as the actual operation symbols of the verifier.
In particular there is no unbounded decoding law in this basis. -/

def markRange (z : ℕ) : ℕ :=
  if z.unpair.2 < (ofNat Trace z.unpair.1).length then 0 else 1

def markYes (z : ℕ) : ℕ := if (entry z).2 = 1 then 0 else 1

theorem markRange_pr : Primrec markRange :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.unpair)
    (traceLen_pr.comp (Primrec.fst.comp Primrec.unpair))) (Primrec.const 0) (Primrec.const 1)

theorem markYes_pr : Primrec markYes :=
  Primrec.ite (Primrec.eq.comp traceBit_pr (Primrec.const 1)) (Primrec.const 0) (Primrec.const 1)

namespace Short

open Tables Frame.RelFormula

def inside (t k : Pure) : FiniteTest := is0 (.prim markRange_pr (Pure.pair t k))

def slot (t k i : Pure) (b : ℕ) : FiniteTest :=
  and (eq (.prim traceKey_pr (Pure.pair t k)) i)
    (iff (is0 (.prim markYes_pr (Pure.pair t k))) (eq (.num b) one))

def none : FiniteTest := neg (inside (.num (encode ([] : Trace))) z)

def single (b : ℕ) : FiniteTest :=
  let t := Pure.prim (traceOne_pr b) x
  and (iff (inside t z) (is0 z)) (slot t O x b)

def double (b : ℕ) : FiniteTest :=
  let t := Pure.bin (traceTwo_pr b 1) x y
  and (iff (inside t z) (or (is0 z) (eq z one))) (and (slot t O x b) (slot t one y 1))

theorem none_standard : FiniteTest.Standard none := by
  intro a b c d
  change markRange (Nat.pair (encode ([] : Trace)) c) ≠ 0
  simp [markRange]

theorem single_standard (b : ℕ) : FiniteTest.Standard (single b) := by
  intro i j k l
  change (markRange (Nat.pair (encode ([(i,b)] : Trace)) k) = 0 ↔ k = 0) ∧
    (Verification.entry (Nat.pair (encode ([(i,b)] : Trace)) 0)).1 = i ∧
    (markYes (Nat.pair (encode ([(i,b)] : Trace)) 0) = 0 ↔
      (Pure.num b).val (FiniteTest.args 0 i j k l) = 1)
  simp [markRange,markYes,Verification.entry]

theorem double_standard (b : ℕ) : FiniteTest.Standard (double b) := by
  intro i j k l
  let t := encode ([(i,b),(j,1)] : Trace)
  change (markRange (Nat.pair t k) = 0 ↔ k = 0 ∨ k = 1) ∧
    ((Verification.entry (Nat.pair t 0)).1 = i ∧
      (markYes (Nat.pair t 0) = 0 ↔ (Pure.num b).val (FiniteTest.args 0 i j k l) = 1)) ∧
    (Verification.entry (Nat.pair t 1)).1 = j ∧ (markYes (Nat.pair t 1) = 0 ↔ 1 = 1)
  simp [t,markRange,markYes,Verification.entry]
  omega

end Short

def traceTests : List FiniteTest :=
  [Short.none,Short.single 0,Short.single 1,Short.double 0,Short.double 1]

theorem standard_traceTests : ∀ p ∈ traceTests, FiniteTest.Standard p := by
  simp only [traceTests,List.forall_mem_cons]
  exact ⟨Short.none_standard,Short.single_standard 0,Short.single_standard 1,
    Short.double_standard 0,Short.double_standard 1,List.forall_mem_nil _⟩

section

variable (C : Frame indexed)

class ShortTraces : Prop where
  laws : indexed = false → ∀ p ∈ traceTests, FiniteTest.Valid C.toCarrier p

instance (D : Frame) : D.ShortTraces where
  laws := by simp

theorem shortTraces_of_tests (h : ∀ p ∈ traceTests, FiniteTest.Valid C.toCarrier p) :
    C.ShortTraces := ⟨fun _ => h⟩

/-- Direct expansion of the test, valid for any interpretation of the
primitive indicators. -/
private theorem trace_raw (Y : C.Num → Prop) (t : C.Num) :
    C.jump Y traceTest t ↔ ∀ k, C.unary markRange_pr (C.pair t k) = C.zero →
      (Y (C.traceKey t k) ↔ C.unary markYes_pr (C.pair t k) = C.zero) := by
  unfold traceTest
  rw [jump,jump,not_exists]
  refine forall_congr' fun k => ?_
  simp only [Formula.iff',jump]
  change ¬ (C.unary markRange_pr (C.pair t k) = C.zero ∧
      ¬ (¬ (Y (C.traceKey t k) ∧ ¬ C.unary markYes_pr (C.pair t k) = C.zero) ∧
         ¬ (C.unary markYes_pr (C.pair t k) = C.zero ∧ ¬ Y (C.traceKey t k)))) ↔ _
  tauto

variable [basis : C.ShortTraces]

theorem trace_nil (Y : C.Num → Prop) : C.jump Y traceTest C.traceEmpty := by
  cases indexed with
  | true => exact C.trace_empty Y
  | false =>
    rw [trace_raw]
    exact fun k h => (basis.laws rfl Short.none (by simp [traceTests])
      C.zero C.zero k C.zero h).elim

private theorem single_iff (Y : C.Num → Prop) (i : C.Num) (b : ℕ)
    (m : Short.single b ∈ traceTests) :
    C.jump Y traceTest (C.traceOne i b) ↔ (Y i ↔ b = 1) := by
  cases indexed with
  | true => exact C.trace_one Y i b
  | false =>
    let t := C.traceOne i b
    have h (k : C.Num) :
        (C.unary markRange_pr (C.pair t k) = C.zero ↔ k = C.zero) ∧
        C.traceKey t C.zero = i ∧
        (C.unary markYes_pr (C.pair t C.zero) = C.zero ↔
          C.calc (FiniteTest.args C.zero i C.zero k C.zero) (Pure.num b) = C.numeral 1) :=
      basis.laws rfl _ m i C.zero k C.zero
    obtain ⟨hi,hb⟩ := (h C.zero).2
    rw [C.calc_num, C.numeral_injective.eq_iff] at hb
    rw [trace_raw]
    constructor
    · intro a
      have e := a _ ((h _).1.mpr rfl)
      rwa [hi,hb] at e
    · intro a k hk
      obtain rfl := (h k).1.mp hk
      rwa [hi,hb]

private theorem double_iff (Y : C.Num → Prop) (i j : C.Num) (b : ℕ)
    (m : Short.double b ∈ traceTests) :
    C.jump Y traceTest (C.traceTwo i j b 1) ↔ (Y i ↔ b = 1) ∧ Y j := by
  cases indexed with
  | true => simp [C.trace_two]
  | false =>
    let t := C.traceTwo i j b 1
    have h (k : C.Num) :
        (C.unary markRange_pr (C.pair t k) = C.zero ↔ k = C.zero ∨ k = C.numeral 1) ∧
        (C.traceKey t C.zero = i ∧
          (C.unary markYes_pr (C.pair t C.zero) = C.zero ↔
            C.calc (FiniteTest.args C.zero i j k C.zero) (Pure.num b) = C.numeral 1)) ∧
        C.traceKey t (C.numeral 1) = j ∧
        (C.unary markYes_pr (C.pair t (C.numeral 1)) = C.zero ↔ C.numeral 1 = C.numeral 1) :=
      basis.laws rfl _ m i j k C.zero
    obtain ⟨⟨hi,hb⟩,hj,hd⟩ := (h C.zero).2
    rw [C.calc_num, C.numeral_injective.eq_iff] at hb
    have yes := hd.mpr rfl
    rw [trace_raw]
    constructor
    · intro a
      have e := a _ ((h _).1.mpr (Or.inl rfl))
      have f := a _ ((h _).1.mpr (Or.inr rfl))
      rw [hi,hb] at e
      rw [hj] at f
      exact ⟨e,f.mpr yes⟩
    · rintro ⟨a,c⟩ k hk
      rcases (h k).1.mp hk with rfl|rfl
      · rwa [hi,hb]
      · rw [hj]
        exact iff_of_true c yes

theorem trace_one_yes (Y : C.Num → Prop) (i : C.Num) :
    C.jump Y traceTest (C.traceOne i 1) ↔ Y i := by
  simp only [single_iff C Y i 1 (by simp [traceTests]),iff_true]

theorem trace_one_no (Y : C.Num → Prop) (i : C.Num) :
    C.jump Y traceTest (C.traceOne i 0) ↔ ¬ Y i := by
  simp [single_iff C Y i 0 (by simp [traceTests])]

theorem trace_pair_yes (Y : C.Num → Prop) (i j : C.Num) :
    C.jump Y traceTest (C.traceTwo i j 1 1) ↔ Y i ∧ Y j := by
  simp only [double_iff C Y i j 1 (by simp [traceTests]),iff_true]

theorem trace_pair_mixed (Y : C.Num → Prop) (i j : C.Num) :
    C.jump Y traceTest (C.traceTwo i j 0 1) ↔ ¬ Y i ∧ Y j := by
  simp [double_iff C Y i j 0 (by simp [traceTests])]

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
