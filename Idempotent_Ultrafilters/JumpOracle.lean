module

public import Idempotent_Ultrafilters.JumpDefine

/-!
# Iteration in the elementary prefix language

For a fixed numerical predicate, adjoin the graph of bounded ordinary
program evaluation in a second column. This is primitive recursive. The
resulting single parameter suffices to express the jump step using only
elementary terms and the previous predicate, even for substitution nodes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump

open Encodable Denumerable Nat.Partrec
open Truth (Rel Primitive Expr Term)

namespace Oracle

def first (B : Rel) : Rel := fun n => B (Nat.pair 0 n)

def graph (n : ℕ) : Prop :=
  Code.evaln n.unpair.2.unpair.2 (ofNat Code n.unpair.1.unpair.1) n.unpair.1.unpair.2 =
    some n.unpair.2.unpair.1

theorem graph_primrec : PrimrecPred graph :=
  let l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  let r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  Primrec.eq.comp (Code.primrec_evaln.comp (((Primrec.snd.comp r).pair
    ((Primrec.ofNat Code).comp (Primrec.fst.comp l))).pair (Primrec.snd.comp l)))
    (Primrec.option_some.comp (Primrec.fst.comp r))

def augment (B : Rel) := Truth.join B {n | graph n}

theorem first_augment (B : Rel) : first (augment B) = B := by
  funext n
  simp [first,augment,Truth.join]

theorem coded {D : Domain} {B : Rel} (H : Primitive D) (h : Coded D B) :
    Coded D (augment B) :=
  Coded.branch (H.atom (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)))
    (H.map h (Primrec.snd.comp Primrec.unpair))
    (H.map (H.atom graph_primrec) (Primrec.snd.comp Primrec.unpair))

noncomputable def lower : Formula → Expr
  | .zero => .eq .arg (.num 0)
  | .read => .prev (.pair (.num 0) .arg)
  | .neg p => .neg (lower p)
  | .both p q => .conj (lower p) (lower q)
  | .ex p => .ex (lower p)
  | .pre _ hf p =>
    .ex (.conj
      (.probe (.pair (.num 1)
        (.pair (.pair (.num (encode (program hf))) (.left .arg)) (.right .arg))))
      (.atArg (.left (.right .arg)) (lower p)))

theorem lower_eval (B Y : Rel) (p : Formula) (n : ℕ) :
    (lower p).eval (augment B) Y n ↔ p.eval (first Y) n := by
  induction p generalizing n with
  | zero | read => rfl
  | neg p ih => exact not_congr (ih _)
  | both p q ih jh => exact and_congr (ih _) (jh _)
  | ex p ih => exact exists_congr fun _ => ih _
  | pre f hf p ih =>
    simp only [lower,Expr.eval,Term.val,Nat.unpair_pair,ih,Formula.eval]
    simp only [augment,Truth.join,graph,Set.mem_ofPred_eq,Nat.unpair_pair,ofNat_encode,
      one_ne_zero,↓reduceIte]
    constructor
    · rintro ⟨a,ha,hp⟩
      have hy := Code.evaln_sound (show a.unpair.1 ∈ Code.evaln a.unpair.2 (program hf) n from ha)
      rw [program_eval,Part.mem_some_iff] at hy
      rwa [hy] at hp
    · intro hp
      obtain ⟨w,hw⟩ := Code.evaln_complete.mp
        (show f n ∈ (program hf).eval n by rw [program_eval,Part.mem_some_iff])
      rw [Option.mem_def] at hw
      exact ⟨Nat.pair (f n) w,by simpa only [Nat.unpair_pair] using hw,
        by simpa only [Nat.unpair_pair] using hp⟩

end Oracle

open Oracle

theorem omega_of_prefix {D : Domain} (H : Primitive D) (h : Truth.TruthSets D) :
    OmegaJumps D := by
  intro B hb
  let p := Expr.atArg (.right .arg) (lower Verification.step)
  obtain ⟨Y,cY,h₀,hs⟩ := Truth.iterate (Truth.comprehension_of_truth H h)
    (h _ (coded H hb)) p
  refine ⟨fun r => first (Y r), H.map cY
    (Primrec.fst.pair (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd)),?_,?_⟩
  · intro n
    exact (h₀ _).trans (by simp [augment,Truth.join])
  · intro r n
    refine (hs _ _).trans ?_
    simp only [p,Expr.eval,Term.val,Nat.unpair_pair,lower_eval,Verification.step_eval]

end Idempotent_Ultrafilters.Higher.Internal.Jump
