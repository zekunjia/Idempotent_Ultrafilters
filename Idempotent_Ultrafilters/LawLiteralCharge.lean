module

public import Idempotent_Ultrafilters.LawLiteralChargeKey

/-! # A single ground code for all finite literal-position probabilities -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge

open ForcingName Set MeasureTheory Filter Words Law.Orbit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

variable (d : System N W v R)

def event (P Q : Finset (Index N)) : Set (Board N d.B) :=
  {b | (∀ i ∈ P, bit d i b = true) ∧ ∀ i ∈ Q, bit d i b = false}

theorem event_clopen (P Q : Finset (Index N)) : IsClopen (event d P Q) := by
  have e : event d P Q = d.tableEvent (P.image (view d)) (Q.image (view d)) := by
    ext b
    simp only [event,System.tableEvent,bit,mem_ofPred_eq,Finset.forall_mem_image]
  rw [e]
  exact d.tableEvent_clopen _ _

def onBit (a x : V) : Prop := ∃ z ∈ x, Reads d a z

theorem onBit_def {k : ℕ} {a x : Env k → V} (ha : Term N a) (hx : Term N x) :
    Definable N fun u => onBit d (a u) (x u) :=
  Tower.bex d.model hx (fun u z => Reads d (a u) z) (reads_def d ha.weaken (first N k))

theorem onBit_key (i : Index N) (x : V) :
    onBit d (key i) x ↔ d.tableKey (view d i) ∈ x := by
  simp only [onBit,reads_key]
  exact ⟨by rintro ⟨_,a,rfl⟩; exact a,fun h => ⟨_,h,rfl⟩⟩

def slice (p q : V) :=
  ZFSet.sep (fun x => (∀ a ∈ p, onBit d a x) ∧ ∀ a ∈ q, ¬onBit d a x) (world N d.H)

theorem slice_internal :
    Internal N (fun z => d.w (slice d (leftPart z) (rightPart z))) := by
  intro k z tz
  apply d.charge.coded
  apply (Term.param (world_mem d.model d.universe_mem)).comprehend d.model
  have s := onBit_def d (first N (k+1)) (first N k).weaken
  exact (Tower.ball d.model (tz.leftPart d.model).weaken _ s).and
    (Tower.ball d.model (tz.rightPart d.model).weaken _ s.neg)

theorem price {P Q : Finset (Index N)} {p q : V} (a : Supports P p) (b : Supports Q q) :
    d.table.toMeasure.real (event d P Q) = d.w (slice d p q) := by
  refine (d.fixed_mass _ (event_clopen d P Q) ?_).2
  intro n
  ext x
  rw [ZFSet.mem_sep,slice,ZFSet.mem_sep]
  refine and_congr_right fun hx => ?_
  simp only [event,mem_ofPred_eq,bit,Bool.eq_false_iff,ne_eq,d.tableBit_true _ n hx,
    a _,b _,Set.forall_mem_image,Finset.mem_coe,onBit_key]

def Cuts (L : V) : Prop :=
  ∀ P Q : Finset (Index N), ∃ p ∈ N, ∃ q ∈ N, Supports P p ∧ Supports Q q ∧
    ∀ i j : ℕ, ZFSet.pair (ZFSet.pair p q) (ZFSet.pair (nat i) (nat j)) ∈ L ↔
      frac i j < d.table.toMeasure.real (event d P Q)

/-- The code is in the smaller model before any listing is selected.
Coordinates are seed digits or ground masks paired with program/gate
addresses. Both signs may constrain any number of different masks. -/
theorem coded : ∃ L ∈ N, Cuts d L := by
  have mw := world_mem d.model (keys_mem d.model)
  have prod := ((Term.param mw).product (Term.param mw) d.model).closed Fin.elim0
    (fun i => Fin.elim0 i)
  obtain ⟨L,ml,cuts⟩ := Internal.code (w := fun z => d.w (slice d (leftPart z) (rightPart z)))
    (slice_internal d) d.model prod
  refine ⟨L,ml,fun P Q => ?_⟩
  obtain ⟨p,mp,ep⟩ := support d.model P
  obtain ⟨q,mq,eq⟩ := support d.model Q
  refine ⟨p,d.model.transitive mw mp,q,d.model.transitive mw mq,ep,eq,fun i j => ?_⟩
  have cut := cuts _ (ZFSet.pair_mem_prod.mpr ⟨mp,mq⟩) i j
  rw [leftPart_pair,rightPart_pair,← price d ep eq] at cut
  exact cut

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge
