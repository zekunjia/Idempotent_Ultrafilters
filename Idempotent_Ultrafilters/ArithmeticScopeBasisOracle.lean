module

public import Idempotent_Ultrafilters.ArithmeticScopeBasis
public import Idempotent_Ultrafilters.RecursiveSyntax

/-! # A single oracle program for the graph of the stage-index function -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Basis

open Denumerable Nat.Partrec Internal.Jump

def answerBit (n : ℕ) := if n = 1 then 1 else 0

theorem answerBit_pr : Primrec answerBit :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
    (Primrec.const _) (Primrec.const _)

theorem answerBit_eq {j n : ℕ} (d : twice j ↔ n = 1) :
    answerBit n = answer j := by simp [answerBit,answer,d]

theorem answer_one (j : ℕ) : twice j ↔ answer j = 1 := by simp [answer]

variable (u v : ℕ → ℕ)

/-- The certificate is a packed list of guesses for the two answer
bits at each stage. Every guess is verified by the returned trace. -/
noncomputable def trial (w : ℕ) : ℕ → ℕ × Trace
  | 0 => (Encodable.encode Code.zero,[])
  | i+1 =>
    let y := trial w i
    let a := (entry w i).unpair
    (changeIndex (y.1,i,answerBit a.1,answerBit a.2),
      (u i,a.1) :: (v (intersectIndex y.1 i),a.2) :: y.2)

theorem trial_pr (hu : Primrec u) (hv : Primrec v) : Primrec₂ (trial u v) := by
  let g (w : ℕ) (m : ℕ × ℕ × Trace) :=
    let a := (entry w m.1).unpair
    (changeIndex (m.2.1,m.1,answerBit a.1,answerBit a.2),
      (u m.1,a.1) :: (v (intersectIndex m.2.1 m.1),a.2) :: m.2.2)
  have h : Primrec₂ g := by
    have m := Primrec.snd (α := ℕ) (β := ℕ × ℕ × Trace)
    have i := Primrec.fst.comp m
    have p := Primrec.fst.comp (Primrec.snd.comp m)
    have a := Primrec.unpair.comp (Arithmetic.entry Primrec.fst i)
    have x := Primrec.fst.comp a
    have y := Primrec.snd.comp a
    exact ((changeIndex_pr.comp (p.pair (i.pair ((answerBit_pr.comp x).pair
      (answerBit_pr.comp y))))).pair (Primrec.list_cons.comp ((hu.comp i).pair x)
        (Primrec.list_cons.comp ((hv.comp (intersect_pr.comp p i)).pair y)
          (Primrec.snd.comp (Primrec.snd.comp m))))).to₂
  exact (Primrec.nat_rec (Primrec.const (Encodable.encode Code.zero,([] : Trace))) h).of_eq
    fun w n => by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun x => g w (n,x)) ih

theorem trial_sound (w n : ℕ) (ok : Matches twice (trial u v w n).2) :
    (trial u v w n).1 = indices u v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trial,matches_cons] at ok
    obtain ⟨a,b,c⟩ := ok
    simp only [trial,answerBit_eq a,answerBit_eq b,ih c,indices]

theorem trial_complete (n : ℕ) : ∃ w, Matches twice (trial u v w n).2 := by
  obtain ⟨w,e⟩ := encode n (fun i =>
    Nat.pair (answer (u i)) (answer (v (intersectIndex (indices u v i) i))))
  refine ⟨w,?_⟩
  induction n with
  | zero => exact matches_nil _
  | succ n ih =>
    have h := ih fun i j => e i (Nat.lt_succ_of_lt j)
    simp only [trial,matches_cons,e n (Nat.lt_succ_self _),Nat.unpair_pair,
      trial_sound u v w n h]
    exact ⟨answer_one _,answer_one _,h⟩

noncomputable def report (z : ℕ) :=
  let p := (z.unpair.1).unpair
  let t := trial u v z.unpair.2 p.1
  if t.1 = p.2 then t.2 else Compiler.reject

theorem report_pr (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun z => Encodable.encode (report u v z)) := by
  have p := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have t := (trial_pr u v hu hv).comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp p)
  exact Primrec.encode.comp (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp t)
    (Primrec.snd.comp p)) (Primrec.snd.comp t) (Primrec.const Compiler.reject))

theorem report_iff (hu : Primrec u) (hv : Primrec v) (n j : ℕ) :
    Halts twice (Encodable.encode (program (report_pr u v hu hv))) (Nat.pair n j) ↔
      indices u v n = j := by
  simp only [Halts,ofNat_encode,program_eval,Part.mem_some_iff,Encodable.encode_inj,
    exists_eq_left,report,Nat.unpair_pair]
  constructor
  · rintro ⟨w,h⟩
    split at h
    · exact (trial_sound u v w n h).symm.trans ‹_›
    · exact (Compiler.never _ h).elim
  · rintro rfl
    obtain ⟨w,h⟩ := trial_complete u v n
    exact ⟨w,by simpa only [trial_sound u v w n h,ite_true]⟩

/-- One numerical index, independent of the stage, semidecides the
graph of a total enumeration of ordinary programs relative to the
second jump. No oracle is needed when running each output program. -/
theorem indices_from_second_jump :
    ∃ e : ℕ, ∃ d : ℕ → ℕ,
      (∀ s j, Halts twice e (Nat.pair s j) ↔ d s = j) ∧
      ∀ s, ComputesSet (ofNat Code (d s)) (stage tests s) := by
  obtain ⟨a,b,x,y,c⟩ := stage_indices
  exact ⟨_,indices a b,report_iff a b x y,c⟩

end Idempotent_Ultrafilters.Higher.Basis
