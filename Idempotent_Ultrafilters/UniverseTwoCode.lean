module

public import Idempotent_Ultrafilters.UniverseTwoStep

/-! # Internal syntax for the frames and their transition relation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Two

open ForcingName Set Words FilterTest

variable {M : Set V} {Z : Set ℕ} {F : Mixed.Family} {k : ℕ}

noncomputable def Frame.code (P : Frame) : V :=
  ZFSet.pair (nat P.b) (ZFSet.pair (real P.left) (real P.right))

theorem Frame.inj : Function.Injective Frame.code := by
  rintro ⟨b,L,R⟩ ⟨c,S,T⟩ e
  simpa only [code,ZFSet.pair_inj,nat_inj.eq_iff,real_inj.eq_iff,Frame.mk.injEq] using e

def Inside (M : Set V) (P : Frame) := P.left ∈ reals M ∧ P.right ∈ reals M

structure FrameTerm (M : Set V) (P : Env k → Frame) : Prop where
  b : Number M (fun v => (P v).b)
  left : RealTerm M (fun v => (P v).left)
  right : RealTerm M (fun v => (P v).right)

variable {P Q : Env k → Frame}

theorem FrameTerm.part (hp : FrameTerm M P) (i : Bool) :
    RealTerm M (fun v => (P v).part i) := by
  cases i
  · exact hp.left
  · exact hp.right

theorem FrameTerm.code (hp : FrameTerm M P) (h : TransitiveZF M) :
    Term M (fun v => (P v).code) :=
  hp.b.pair (hp.left.pair hp.right h) h

theorem FrameTerm.up (hp : FrameTerm M P) : FrameTerm M (fun v : Env (k+3) =>
    P (drop (drop (drop v)))) :=
  ⟨hp.b.lift.lift.lift,hp.left.weaken.weaken.weaken,hp.right.weaken.weaken.weaken⟩

theorem exFrame (h : TransitiveZF M) (T : Env k → Frame → Prop)
    (ht : ∀ P : Env (k+3) → Frame, FrameTerm M P →
      Definable M (fun v => T (drop (drop (drop v))) (P v))) :
    Definable M (fun v => ∃ p, Inside M p ∧ T v p) := by
  have hd : Definable M (fun v => ∃ b, ∃ L ∈ reals M, ∃ R ∈ reals M, T v ⟨b,L,R⟩) := by
    apply exNat h
    apply exReal h
    apply exReal h
    exact ht (fun v => ⟨num (drop (drop v) 0),asReal (drop v 0),asReal (v 0)⟩)
      ⟨((first M k).num h).lift.lift,((first M (k+1)).toReal h).weaken,
        (first M (k+2)).toReal h⟩
  apply hd.congr
  intro v _
  constructor
  · exact fun ⟨b,L,hL,R,hR,e⟩ => ⟨⟨b,L,R⟩,⟨hL,hR⟩,e⟩
  · exact fun ⟨p,⟨hL,hR⟩,e⟩ => ⟨p.b,_,hL,_,hR,e⟩

private theorem booleans {T : Env k → Bool → Prop}
    (ht : ∀ i, Definable M (fun v => T v i)) : Definable M (fun v => ∀ i, T v i) := by
  apply ((ht false).and (ht true)).congr
  exact fun _ _ => ⟨fun e i => by cases i; exact e.1; exact e.2,fun e => ⟨e _,e _⟩⟩

private theorem lt_def {a b : Env k → ℕ} (ha : Number M a) (hb : Number M b) :
    Definable M (fun v => a v < b v) := (ha.mem hb).congr fun _ _ => nat_mem

private theorem bound (h : TransitiveZF M) {a : Env k → Set ℕ} {b : Env k → ℕ}
    (ha : RealTerm M a) (hb : Number M b) : Definable M (fun v => a v ⊆ Iio (b v)) := by
  have j := (first M k).num h
  exact (allNat h (fun v i => i ∈ a v → i < b v)
    ((digit j ha.weaken).imp (lt_def j hb.lift))).congr fun _ _ =>
      ⟨fun e _ hi => e _ hi,fun e _ hi => e hi⟩

theorem good_def (h : TransitiveZF M) (hz : Z ∈ reals M) (hf : family F ∈ M)
    (hp : FrameTerm M P) : Definable M (fun v => Good Z F (P v)) := by
  have z : RealTerm M (fun _ : Env k => Z) := Term.param hz
  unfold Good
  refine (digit hp.b z).and (Definable.and ?_ ?_)
  · apply booleans
    intro i
    have x := hp.part i
    exact (subsetReal h x z).and ((bound h x hp.b).and
      ((x.mem (Term.param hf)).congr fun _ _ => mem_family))
  · apply exNat h
    have m := (first M k).num h
    exact (lt_def m hp.b.lift).and (bound h hp.right.weaken m)

theorem next_def (h : TransitiveZF M) (hp : FrameTerm M P) (hq : FrameTerm M Q) :
    Definable M (fun v => Next (P v) (Q v)) := by
  unfold Next
  refine (lt_def hp.b hq.b).and (Definable.and ?_ ?_)
  · apply booleans
    intro i
    refine (digit hp.b (hq.part i)).and ?_
    apply allNat h
    have j := (first M k).num h
    exact (lt_def j hp.b.lift).imp
      ((digit j (hq.part i).weaken).iff (digit j (hp.part i).weaken))
  · apply allNat h
    have a := (first M k).num h
    refine (digit a hq.left.weaken).imp ?_
    apply allNat h
    have j := (first M (k+1)).num h
    exact (digit j hq.right.weaken.weaken).imp
      ((lt_def j a.lift).imp (Diagonal.le j hp.b.lift.lift))

end Idempotent_Ultrafilters.Universe.Two
