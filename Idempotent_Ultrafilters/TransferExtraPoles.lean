module

public import Idempotent_Ultrafilters.TransferExtraParameters
public import Idempotent_Ultrafilters.ArrayRecordLogic
public import Idempotent_Ultrafilters.UniverseEnlarge

/-! # Definable pairs of incompatible tests for coherent decisions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName RelativeL Set

variable {M W : Set V}

/-- A single real parameter suffices to make all the sections of an
internal relation definable in the outer model, with parameters taken
from any ordinal-preserving inner model containing that real. -/
theorem RelativeL.sections (hw : TransitiveZF W) {C : V} (mc : C ∈ overReals W) :
    ∃ z ∈ reals W, ∀ B : Set V, TransitiveZF B → B ⊆ W →
      (∀ x ∈ W, x.IsOrdinal → x ∈ B) → z ∈ reals B →
      ∀ A ∈ B, ∃ y ∈ B, ∃ ψ : Formula 2, ∀ X ∈ W,
        (ZFSet.pair A X ∈ C ↔ ψ.sat W (args y X)) := by
  obtain ⟨φ,f⟩ := membership_formula hw
  obtain ⟨z,mz,δ,md,od,mem⟩ := f C mc
  refine ⟨z,mz,fun B hb sub ord bz A ba => ?_⟩
  let v (r : Env 1) : Env 3 := Fin.cons (ZFSet.pair A (r 0)) (args δ (real z))
  have param {x : V} (mx : x ∈ B) : Expr W B (fun _ : Env 1 => x) := Expr.param ⟨sub mx,mx⟩
  have u : ∀ i, Expr W B (fun r => v r i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact (param ba).pair (top W B 0) hw
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa only [v,args,Fin.cons_succ,Fin.cons_zero] using param bz
      | succ _ => simpa only [v,args,Fin.cons_succ] using param (ord _ md od)
  have closed {l : ℕ} {g : Env l → V} (t : Expr W B g) :
      Named W B (fun r => g r ∈ W) :=
    (t.eq t).congr fun r hr => iff_of_true rfl (t.closed r hr)
  have d := Named.instantiate (Set.Subset.rfl (s := W)) closed φ (e := v) u
  obtain ⟨y,my,ψ,eq⟩ := pack_named hw hb.empty (fun _ a _ b => ordered_mem hb a.2 b.2) d
  exact ⟨y,my.2,ψ,fun X mx => (mem _ (ordered_mem hw (sub ba) mx)).trans (eq X mx)⟩

namespace Arrays

open Words

variable {R : Words.Family}

/-- The negative pole excludes infinite intersections with any positive
occurrence. This only uses a definition of the *positive* occurrences. -/
def Pole (M : Set V) (R : Words.Family) (b : Bool) (A X : Set ℕ) : Prop :=
  if b then ∃ Y ∈ reals M, Occurs R (mask A) true Y ∧ X ⊆ Y
  else ∀ Y ∈ reals M, Occurs R (mask A) true Y → ¬ (X ∩ Y).Infinite

theorem Recorded.poles (d : Recorded M R) (h : TransitiveZF M) (b : Bool) :
    ∃ C ∈ M, ∀ A ∈ reals M, ∀ X ∈ reals M,
      ZFSet.pair (real A) (real X) ∈ C ↔ Pole M R b A X := by
  have det : Definable M fun v : Env 2 => Pole M R b (asReal (v 0)) (asReal (v 1)) := by
    have read : Definable M fun v : Env 3 => Occurs R (mask (asReal (v 1))) true (asReal (v 0)) :=
      d.reindex (Fin.cons (0 : Fin 3) (fun _ : Fin 1 => 1))
    have x := (first M 0).weaken.weaken.toReal h
    have y := (first M 2).toReal h
    cases b
    · apply FilterTest.forallReal h
        (fun v Y => Occurs R (mask (asReal (v 0))) true Y → ¬ (asReal (v 1) ∩ Y).Infinite)
      exact read.imp (infinite_def h (interReal h x y)).neg
    · apply exReal h
        (fun v Y => Occurs R (mask (asReal (v 0))) true Y ∧ asReal (v 1) ⊆ Y)
      exact read.and (subsetReal h x y)
  obtain ⟨C,mc,e⟩ := relation_set h (reals_mem h) (reals_mem h)
    (R := fun u v => Pole M R b (asReal u) (asReal v)) det
  refine ⟨C,mc,fun A ma X mx => ?_⟩
  rw [e]
  constructor
  · rintro ⟨x,_,y,_,t,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    simpa only [asReal_real] using t
  · intro t
    exact ⟨_,mem_family.mpr ma,_,mem_family.mpr mx,by simpa only [asReal_real],rfl⟩

end Arrays
end Idempotent_Ultrafilters.Universe
