module

public import Idempotent_Ultrafilters.ArithmeticScopeOpen

/-!
# Primitive recursive reindexing of a single satisfaction real

The three tracks are the positive region, the negative region and the
common sequence of dense tests. Their addresses are independent of the
oracle and of the compositional satisfaction real chosen for that oracle.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

variable {C : Frame} {f : ℕ → ℕ}

def track (hf : Primrec f) (T : C.Real) (k : ℕ) (i w : C.Num) :=
  C.read T (C.unary hf (C.pair (C.numeral k) (C.pair i w))) = C.zero

theorem track_numeric (hf : Primrec f) (T : C.Real) (k : ℕ) : Binary C (track hf T k) :=
  Numeric.zero (Poly.read T (((Poly.const (C.numeral k)).pair
    (Poly.last.wk.pair Poly.last)).unary hf))

theorem track_codes (C : Frame) :
    ∃ f : ℕ → ℕ, ∃ hf : Primrec f, ∀ (B T : C.Real) (O : C.Num → C.Num → Prop),
      C.Projects → C.Clauses (source C B) T → Binary C O →
      C.update.lift.Rows (Op.initial C (seed B)) O →
      track hf T 0 = positive C O ∧
      track hf T 1 = (fun i => C.Avoid (positive C O i)) ∧
      track hf T 2 = requirements C O := by
  obtain ⟨p,hp⟩ := C.update_presented.step (E := source C)
  obtain ⟨q,hq⟩ := seed_turn (C := C)
  have l := Primrec.fst.comp Primrec.unpair
  have r := l.comp l
  have s := Primrec.succ.comp r
  obtain ⟨_,u,a⟩ := (plus_turn (C := C)).lookup p q s
  obtain ⟨_,v,b⟩ := (minus_turn (C := C)).lookup p q s
  obtain ⟨_,d,c⟩ := (demand_turn (C := C)).lookup p q r
  obtain ⟨f,hf,e⟩ := combine u v d
  refine ⟨f,hf,fun B T O hu h o t => ?_⟩
  have start (z) := (t.1 z).trans (hq B (source C B) z).symm
  have step (j z) := (t.2 j z).trans (hp B (O j) z).symm
  have z (i w : C.Num) : C.unary r (C.pair i w) = C.left i := by
    rw [show C.unary r _ = _ from C.unary_comp l l (C.pair i w)]
    exact congrArg C.left (C.left_pair i w)
  have j (i w : C.Num) : C.unary s (C.pair i w) = C.succ (C.left i) := by
    have x := Computes.var C (fun _ => C.pair i w) 0
    exact (((x.unary s).eq (x.unary r).succ).valid (fun _ => rfl)).trans
      (congrArg C.succ (z i w))
  refine ⟨?_,?_,?_⟩ <;> funext i w <;> apply propext
  · unfold track
    rw [show C.numeral 0 = C.zero from rfl,(e C _).1,a B T O hu h o start step,j,
      left_pair,right_pair]
    rfl
  · unfold track
    rw [(e C _).2.1,b B T O hu h o start step,j,left_pair,right_pair]
    rfl
  · unfold track
    rw [(e C _).2.2,c B T O hu h o start step,z,left_pair,right_pair]
    rfl

/-- The signs are sound on every binary sequence meeting the
requirements, and incompatible even on words outside the requirements. -/
def Represents (hf : Primrec f) (B T : C.Real) : Prop :=
  (∀ i, C.Up (track hf T 0 i)) ∧
  (∀ i, C.Up (track hf T 1 i)) ∧
  (∀ i, C.Up (track hf T 2 i)) ∧
  (∀ i, C.Dense fun w => track hf T 0 i w ∨ track hf T 1 i w) ∧
  (∀ i w, track hf T 0 i w → ¬ track hf T 1 i w) ∧
  (∀ i, C.Dense (track hf T 2 i)) ∧
  ∀ X, (∀ i, C.Hits X (track hf T 2 i)) → ∀ i,
    (C.Hits X (track hf T 0 i) ↔ asserts B i X) ∧
    (C.Hits X (track hf T 1 i) → ¬ asserts B i X)

theorem Represents.baire {B T : C.Real} {hf : Primrec f}
    (e : Represents hf B T) : C.Baire (asserts B) true := by
  obtain ⟨a,b,d,h,k,r,t⟩ := e
  exact ⟨_,_,_,track_numeric hf T 0,track_numeric hf T 1,track_numeric hf T 2,a,b,d,h,
    fun _ => k,r,fun X _ m i => ⟨(t X m i).1.mp,(t X m i).2⟩⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame.Scope

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

open Scope

theorem SatAll.baire_from_one {C : Frame} (ht : C.SatAll) :
    ∃ f : ℕ → ℕ, ∃ hf : Primrec f, ∀ B T, C.Clauses (source C B) T → Represents hf B T := by
  obtain ⟨f,hf,codes⟩ := track_codes C
  have hu : C.Projects := ⟨C.project_of_sat ht⟩
  refine ⟨f,hf,fun B T h => ?_⟩
  have m : Numeric C [N] (fun e => source C B e.2) := Numeric.zero (Poly.read B Poly.last)
  obtain ⟨q,hq⟩ := seed_turn (C := C)
  have a : Numeric C [N] (fun e => Op.initial C (seed B) e.2) :=
    (run_numeric hu m m q).congr fun _ => hq B _ _
  obtain ⟨O,o,t⟩ := C.update.lift.iterate hu ht.iterations a
  obtain ⟨pos,neg,req⟩ := codes B T O hu h o t
  have u := Op.sections_up hu o t (seed_up B)
  have v (i) : C.Up (Scope.positive C O i) := u _ _
  unfold Represents
  rw [pos,neg,req]
  refine ⟨v,fun _ => C.avoid_up _,fun i => (demands_dense u i).1,
    fun _ => C.decision_dense _,fun _ w e g => g w (C.prefix_refl _) e,
    fun i => (demands_dense u i).2,fun X j i => ?_⟩
  have eq := positive_iff ht hu o t u j i
  refine ⟨eq,fun no yes => ?_⟩
  obtain ⟨w,_,b,c⟩ := ((eq.mpr yes).inter no (v i) (C.avoid_up _))
  exact c w (C.prefix_refl w) b

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
