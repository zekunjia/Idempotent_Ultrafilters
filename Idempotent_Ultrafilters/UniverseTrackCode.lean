module

public import Idempotent_Ultrafilters.UniverseTrack

/-! # Coding edges determined by labelled tracks -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Track

open ForcingName

variable {M : Set V}

def EdgeInternal (M : Set V) (P : ℕ → ℕ → Rule) : Prop :=
  ∀ {k} {i j n : Env k → ℕ} {X : Env k → Set ℕ} {r : Env k → V},
    Number M i → Number M j → Number M n → RealTerm M X → Term M r →
      Definable M fun v => P (i v) (j v) (n v) (X v) (readAt (r v))

/-- Existential projection of the stage index gives a relation on the
numerals in the model, without requiring a uniform bound on the stage. -/
theorem edge_code (h : TransitiveZF M) {P : ℕ → ℕ → Rule} (hp : EdgeInternal M P)
    {X : Set ℕ} (hx : X ∈ reals M) {s : ℕ → V} (hs : omegaGraph s ∈ M) :
    ∃ R ∈ M, ∀ i j : ℕ, ZFSet.pair (nat i) (nat j) ∈ R ↔ ∃ n : ℕ, P i j n X s := by
  let Q (x y : V) := ∃ n : ℕ, P (num x) (num y) n X (readAt (omegaGraph s))
  have d : Definable M (fun v : Env 2 => Q (v 0) (v 1)) := by
    unfold Q
    apply exNat h
    exact hp ((first M 1).num h).lift ((first M 0).num h).lift.lift
      ((first M 2).num h) (X := fun _ => X) (Term.param hx) (Term.param hs)
  obtain ⟨R,hr,er⟩ := relation_set h h.infinity h.infinity (R := Q) d
  have read : readAt (omegaGraph s) = s := funext (readAt_graph s)
  refine ⟨R,hr,fun i j => ?_⟩
  rw [er]
  constructor
  · rintro ⟨x,_,y,_,q,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    simpa only [Q,num_nat,read] using q
  · exact fun q => ⟨_,nat_mem_omega i,_,nat_mem_omega j,by simpa only [Q,num_nat,read],rfl⟩

end Idempotent_Ultrafilters.Universe.Track
