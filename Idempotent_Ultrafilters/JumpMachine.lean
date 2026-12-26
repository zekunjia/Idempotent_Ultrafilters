module

public import Idempotent_Ultrafilters.InternalHolds
public import Mathlib.Computability.PartrecCode

/-!
# A numerical oracle program language

A program is an ordinary partial recursive code enumerating finite lists
of signed oracle queries. On input n it halts when some certificate w
causes the program to emit a list all of whose answers are correct.
Both the certificate and the fuel for a successful run are natural
numbers. There is no oracle for formula evaluation.

The jump uses the program's own numerical index as the input. The
subsequent results concern standard-number domains and this specific
program model, not derivability in a formal proof calculus.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Encodable Denumerable Nat.Partrec
open Truth (Rel Primitive)

abbrev Trace := List (ℕ × ℕ)

def Matches (B : Rel) (l : Trace) : Prop :=
  ∀ i < l.length, B (l.getI i).1 ↔ (l.getI i).2 = 1

def Halts (B : Rel) (e n : ℕ) : Prop :=
  ∃ w : ℕ, ∃ l : Trace, encode l ∈ (ofNat Code e).eval (Nat.pair n w) ∧ Matches B l

def jump (B : Rel) : Rel := fun e => Halts B e e

def OmegaJump (B : Rel) (J : ℕ → Rel) : Prop :=
  (∀ n, J 0 n ↔ B n) ∧ ∀ r n, J (r+1) n ↔ jump (J r) n

def HasOmega (D : Domain) (B : Rel) : Prop :=
  ∃ J : ℕ → Rel, Coded D (fun a : ℕ × ℕ => J a.1 a.2) ∧ OmegaJump B J

def OmegaJumps (D : Domain) : Prop := ∀ B, Coded D B → HasOmega D B

/-- Fix one particular ordinary program for each primitive recursive map. -/
noncomputable def program {f : ℕ → ℕ} (hf : Primrec f) : Code :=
  Classical.choose (Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf)))

theorem program_eval {f : ℕ → ℕ} (hf : Primrec f) (n : ℕ) :
    (program hf).eval n = Part.some (f n) := by
  unfold program
  rw [Classical.choose_spec (Code.exists_code.mp
    (Nat.Partrec.of_primrec (Primrec.nat_iff.mp hf)))]
  rfl

/-- Specialize a certificate generator at a fixed argument; ignore the
diagonal input of the resulting program but keep the candidate certificate. -/
def index (c : Code) (a : ℕ) : ℕ := encode (Code.comp (c.curry a) .right)

theorem index_primrec : Primrec₂ index :=
  (Primrec.encode.comp (Code.primrec₂_comp.comp
    (Code.primrec₂_curry.comp Primrec.fst Primrec.snd) (Primrec.const Code.right))).to₂

theorem jump_index (B : Rel) (c : Code) (a : ℕ) :
    jump B (index c a) ↔
      ∃ w, ∃ l : Trace, encode l ∈ c.eval (Nat.pair a w) ∧ Matches B l := by
  have he (w) : (ofNat Code (index c a)).eval (Nat.pair (index c a) w) =
      c.eval (Nat.pair a w) := by
    rw [show ofNat Code (index c a) = Code.comp (c.curry a) .right from ofNat_encode _]
    rw [Code.eval]
    change (Part.some (Nat.pair (index c a) w).unpair.2).bind (c.curry a).eval = _
    rw [Nat.unpair_pair]
    exact (Part.bind_some w (fun x => (c.curry a).eval x)).trans (Code.eval_curry _ _ _)
  simp only [jump,Halts,he]

theorem jump_generated {B : Rel} {c : Code} {a : ℕ} {f : ℕ → Trace}
    (hc : ∀ w, c.eval (Nat.pair a w) = Part.some (encode (f w))) :
    jump B (index c a) ↔ ∃ w, Matches B (f w) := by
  rw [jump_index]
  simp only [hc,Part.mem_some_iff,encode_inj,exists_eq_left]

theorem matches_cons (B : Rel) (i b : ℕ) (l : Trace) :
    Matches B ((i,b) :: l) ↔ (B i ↔ b = 1) ∧ Matches B l := by
  constructor
  · exact fun h => ⟨h 0 (by simp),fun n hn => h (n+1) (Nat.succ_lt_succ hn)⟩
  · rintro ⟨h,h'⟩ (_|n) hn
    · exact h
    · exact h' n (Nat.lt_of_succ_lt_succ hn)

theorem matches_nil (B : Rel) : Matches B [] := fun _ h => (Nat.not_lt_zero _ h).elim

/-- Numerical projection is available from the first jump alone. -/
theorem comprehension {D : Domain} (H : Primitive D) (h : OmegaJumps D) :
    Comprehension D := by
  refine ⟨H.atom,H.map,?_⟩
  intro α β _ _ P hP
  obtain ⟨f,hf⟩ := hP
  let X : Rel := fun n => f.val n = 0 ∧ n.unpair.2 ∈ Set.range (encode : β → ℕ)
  have hX : Coded D X := by
    have c : Coded D (fun n : ℕ => f.val n = 0) := ⟨f,fun _ => Iff.rfl⟩
    exact c.conj (H.atom (Primcodable.mem_range_encode.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨J,hJ,h₀,h₁⟩ := h X hX
  have gen : Primrec (fun n : ℕ => encode ([(n,1)] : Trace)) :=
    Primrec.encode.comp (Primrec.list_cons.comp (Primrec.id.pair (Primrec.const 1))
      (Primrec.const []))
  let c := program gen
  have g : Primrec (fun a : α => (1, index c (encode a)) : α → ℕ × ℕ) :=
    (Primrec.const 1).pair (index_primrec.comp (Primrec.const c) Primrec.encode)
  refine (H.map hJ g).of_iff fun a => ?_
  have q := jump_generated (B := J 0) (c := c) (a := encode a)
    (f := fun w => [(Nat.pair (encode a) w,1)]) (fun _ => program_eval gen _)
  refine (h₁ 0 _).trans (q.trans ?_)
  simp only [matches_cons,matches_nil,iff_true,and_true,h₀,X,Nat.unpair_pair]
  constructor
  · rintro ⟨n,hn,b,rfl⟩
    exact ⟨b,(hf (a,b)).mp hn⟩
  · rintro ⟨b,hb⟩
    exact ⟨encode b,(hf (a,b)).mpr hb,b,rfl⟩

end Idempotent_Ultrafilters.Higher.Internal.Jump
