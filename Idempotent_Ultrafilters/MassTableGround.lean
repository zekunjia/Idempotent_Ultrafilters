module

public import Idempotent_Ultrafilters.MassTableCode

/-!
# A ground code for the finite-dimensional distributions

Each observation is a seed digit or the answer at a label translated
by a ground mask. Positive and negative requirements are represented
by two finite sets of coordinates. One set in the ground model records
all strict rational lower bounds for the resulting probabilities.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set MeasureTheory
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} (d : System N W v R)

set_option synthInstance.maxSize 512

abbrev TableIndex := ℕ ⊕ Member (masks N) × Member d.B

noncomputable def tableKey : d.TableIndex → V
  | .inl i => nat i
  | .inr (g,t) => ZFSet.pair g.val t.val

def tableBit : d.TableIndex → Board N d.B → Bool
  | .inl i => fun b => b (origin d.model,.inl i)
  | .inr (g,t) => fun b => b (g,.inr (t,none))

/-- The coordinates used for the finite distributions are precisely
the elements of a set in the smaller model. -/
theorem tableKey_bijective :
    Function.Injective d.tableKey ∧ range d.tableKey = {z | z ∈ coords N d.B} := by
  constructor
  · rintro (i|⟨g,t⟩) (j|⟨a,s⟩) e
    · exact congrArg Sum.inl (nat_inj e)
    · change nat i = ZFSet.pair a.val s.val at e
      exact (pair_not_omega a.val s.val (e ▸ nat_mem_omega i)).elim
    · change ZFSet.pair g.val t.val = nat j at e
      exact (pair_not_omega g.val t.val (e.symm ▸ nat_mem_omega j)).elim
    · obtain ⟨l,r⟩ := ZFSet.pair_inj.mp e
      exact congrArg Sum.inr (Prod.ext (Subtype.ext l) (Subtype.ext r))
  · ext z
    change z ∈ range d.tableKey ↔ z ∈ coords N d.B
    rw [mem_coords]
    constructor
    · rintro ⟨i|⟨g,t⟩,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨_,g.property,_,t.property,rfl⟩
    · rintro (⟨i,rfl⟩|⟨g,hg,t,ht,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr (⟨g,hg⟩,⟨t,ht⟩),rfl⟩

theorem tableKey_mem (i : d.TableIndex) : d.tableKey i ∈ coords N d.H := by
  rcases i with i | ⟨g,t⟩
  · exact nat_coords _ _ _
  · exact pair_coords g.property (d.sub t.property)

theorem tableBit_true (i : d.TableIndex) (n : ℕ) {x : V} (hx : x ∈ world N d.H) :
    d.tableBit i (board N d.H d.B n x) = true ↔ d.tableKey i ∈ x := by
  rcases i with i | ⟨g,t⟩
  · simp only [tableBit,board,origin,turn_empty hx,read,decide_eq_true_eq,tableKey]
  · simp only [tableBit,board,read,decide_eq_true_eq,
      pair_turn (empty_mask d.model) (d.sub t.property),symm_empty,tableKey]

theorem tableBit_continuous (i : d.TableIndex) : Continuous (d.tableBit i) := by
  rcases i with i | ⟨g,t⟩ <;> exact continuous_apply _

def tableEvent (P Q : Finset d.TableIndex) : Set (Board N d.B) :=
  {b | (∀ i ∈ P, d.tableBit i b = true) ∧ ∀ i ∈ Q, d.tableBit i b = false}

theorem tableEvent_clopen (P Q : Finset d.TableIndex) : IsClopen (d.tableEvent P Q) := by
  have cl (F : Finset d.TableIndex) (t : Bool) :
      IsClopen {b | ∀ z ∈ F, d.tableBit z b = t} := by
    simp only [ofPred_forall]
    exact F.finite_toSet.isClopen_biInter fun i _ =>
      (isClopen_discrete {t}).preimage (d.tableBit_continuous i)
  exact (cl P true).inter (cl Q false)

theorem table_support (P : Finset d.TableIndex) :
    ∃ p ∈ world N d.H, ∀ z, z ∈ p ↔ z ∈ d.tableKey '' (P : Set d.TableIndex) := by
  have sub : ∀ z ∈ d.tableKey '' (P : Set d.TableIndex), z ∈ coords N d.H := by
    rintro _ ⟨i,_,rfl⟩
    exact d.tableKey_mem i
  have m := coords_mem d.model d.universe_mem
  obtain ⟨p,mp,eq⟩ := finite_collection d.model (P.finite_toSet.image d.tableKey)
    (fun z hz => d.model.transitive m (sub z hz))
  exact ⟨p,mem_internalPower.mpr ⟨mp,fun z hz => sub z ((eq z).mp hz)⟩,eq⟩

private def tableSlice (p q : V) :=
  ZFSet.sep (fun x => (∀ z ∈ p, z ∈ x) ∧ ∀ z ∈ q, z ∉ x) (world N d.H)

private theorem tableSlice_internal :
    Internal N (fun z => d.w (d.tableSlice (leftPart z) (rightPart z))) := by
  intro k z tz
  apply d.charge.coded
  apply (Term.param (world_mem d.model d.universe_mem)).comprehend d.model
  have m := (first N (k+1)).mem (first N k).weaken
  exact (Tower.ball d.model (tz.leftPart d.model).weaken _ m).and
    (Tower.ball d.model (tz.rightPart d.model).weaken _ m.neg)

private theorem tableSlice_mass (P Q : Finset d.TableIndex) {p q : V}
    (ep : ∀ z, z ∈ p ↔ z ∈ d.tableKey '' (P : Set d.TableIndex))
    (eq : ∀ z, z ∈ q ↔ z ∈ d.tableKey '' (Q : Set d.TableIndex)) :
    d.table.toMeasure.real (d.tableEvent P Q) = d.w (d.tableSlice p q) := by
  refine (d.fixed_mass _ (d.tableEvent_clopen P Q) ?_).2
  intro n
  ext x
  rw [ZFSet.mem_sep,tableSlice,ZFSet.mem_sep]
  refine and_congr_right fun hx => ?_
  simp only [tableEvent,mem_ofPred_eq,Bool.eq_false_iff,ne_eq,d.tableBit_true _ n hx,ep,eq,
    Set.forall_mem_image,Finset.mem_coe]

/-- A single cylinder-probability code in the ground model. The code
does not depend on any enumeration of the labels in the extension. -/
theorem table_code :
    ∃ L ∈ N, ∀ P Q : Finset d.TableIndex, ∃ p ∈ N, ∃ q ∈ N,
      (∀ z, z ∈ p ↔ z ∈ d.tableKey '' (P : Set d.TableIndex)) ∧
      (∀ z, z ∈ q ↔ z ∈ d.tableKey '' (Q : Set d.TableIndex)) ∧
      ∀ i j : ℕ, ZFSet.pair (ZFSet.pair p q) (ZFSet.pair (nat i) (nat j)) ∈ L ↔
        frac i j < d.table.toMeasure.real
          {b | (∀ z ∈ P, d.tableBit z b = true) ∧ ∀ z ∈ Q, d.tableBit z b = false} := by
  have mw := world_mem d.model d.universe_mem
  have prod := ((Term.param mw).product (Term.param mw) d.model).closed Fin.elim0
    (fun i => Fin.elim0 i)
  obtain ⟨L,ml,cuts⟩ := Internal.code (w := fun z => d.w (d.tableSlice (leftPart z) (rightPart z)))
    d.tableSlice_internal d.model prod
  refine ⟨L,ml,fun P Q => ?_⟩
  obtain ⟨p,mp,ep⟩ := d.table_support P
  obtain ⟨q,mq,eq⟩ := d.table_support Q
  refine ⟨p,d.model.transitive mw mp,q,d.model.transitive mw mq,ep,eq,fun i j => ?_⟩
  have cut := cuts _ (ZFSet.pair_mem_prod.mpr ⟨mp,mq⟩) i j
  rw [leftPart_pair,rightPart_pair,← d.tableSlice_mass P Q ep eq] at cut
  exact cut

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
