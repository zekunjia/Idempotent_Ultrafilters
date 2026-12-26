module

public import Idempotent_Ultrafilters.RelTagValues
public import Idempotent_Ultrafilters.ArrayRecordLogic
public import Idempotent_Ultrafilters.UniverseInfinite

/-! # Definability of both signs using the original array records -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

open Arrays
variable {F : Words.Family} {k : ℕ} {a y : Env k → Set ℕ}

def Responds (x : V) (b : Bool) (A Y : Set ℕ) : Prop :=
  ∀ z ∈ x, (Y ∩ asReal (readAt z 0)).Infinite →
    ∀ i, (Arrays.mask A = Arrays.mask (listed z i) ∨
      Arrays.mask A = Arrays.mask (returns z i)) → (b = true ↔ flag z i)

theorem responds_iff {x : V} (e : ∀ z : V, z ∈ x ↔ ∃ I, ∃ S : Solution I, F I S ∧ record S = z)
    (b : Bool) (A Y : Set ℕ) : Responds x b A Y ↔ SoundOn F (Arrays.mask A) b Y := by
  constructor
  · rintro r c Z ⟨I,S,a,rfl,i,rfl,v⟩ inf
    have u := r (record S) ((e _).mpr ⟨I,S,a,rfl⟩)
    rw [show readAt (record S) 0 = real (range S.y) by rw [record,readAt_graph,fields],
      asReal_real] at u
    have d := u inf i (by rw [listed_eq, returns_eq]; exact v)
    exact Bool.eq_iff_iff.mpr (d.trans (flag_eq _ _))
  · intro s z hz inf i v
    obtain ⟨I,S,a,rfl⟩ := (e _).mp hz
    simp only [record,readAt_graph,fields,asReal_real] at inf
    rw [listed_eq, returns_eq] at v
    rw [flag_eq,s _ _ ⟨I,S,a,rfl,i,rfl,v⟩ inf]

theorem sound_def (h : TransitiveZF M) (t : Arrays.Internal M F) (b : Bool)
    (ha : RealTerm M a) (hy : RealTerm M y) :
    Definable M fun v => SoundOn F (Arrays.mask (a v)) b (y v) := by
  obtain ⟨x,mx,e⟩ := t
  apply Definable.congr _ (fun _ _ => responds_iff e _ _ _)
  apply Tower.ball h (Term.param mx)
  have z := first M k
  have r := (z.readAt (i := fun _ => 0) (Term.param (nat_mem_model h 0)) h).toReal h
  apply (infinite_def h (interReal h hy.weaken r)).imp
  apply allNat h
  have i := (first M (k+1)).num h
  apply ((mask_test h ha.weaken.weaken (listed_term h z.weaken i)).or
    (mask_test h ha.weaken.weaken (returns_term h z.weaken i))).imp
  have d := flag_test h z.weaken i
  cases b
  · exact d.neg.congr fun _ _ => by simp
  · exact d.congr fun _ _ => by simp

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
