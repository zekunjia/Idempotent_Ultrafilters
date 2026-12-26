module

public import Idempotent_Ultrafilters.SampleCardEvents
public import Idempotent_Ultrafilters.SampleCardCodes
public import Idempotent_Ultrafilters.SampleCardList

/-! # Ground tables for the readings of all allowed requests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName

variable {B : Set V} {I : Type} [Preorder I] {S : Site B I} {z L U : V}
  {k : ℕ} {r : Env k → V}

theorem mask_term (h : TransitiveZF B) (N : SampleNames S) (mz : z ∈ B) (hr : Term B r) :
    Term B fun v => mask N z (r v) :=
  S.region_term h (Term.param N.rows_mem)
    ((Term.param mz).pair (((hr.leftPart h).rightPart h).num h) h)

theorem answer_term (h : TransitiveZF B) (N : SampleNames S) (hr : Term B r) :
    Term B fun v => answer N (r v) :=
  S.region_term h (Term.param N.yes_mem) (((hr.rightPart h).leftPart h).leftPart h)

theorem digit_term (h : TransitiveZF B) (N : SampleNames S) (hr : Term B r) :
    Term B fun v => digit N (r v) := by
  have a := (hr.rightPart h).leftPart h
  exact S.region_term h (Term.param N.rows_mem) ((a.leftPart h).pair ((a.rightPart h).num h) h)

private noncomputable def readKey (x : V) := option (leftPart x) (num (rightPart x))

private theorem readKey_pair (r : V) (i : ℕ) : readKey (ZFSet.pair r (nat i)) = option r i := by
  simp only [readKey,leftPart_pair,rightPart_pair,num_nat]

private theorem readKey_term (h : TransitiveZF B) (hr : Term B r) :
    Term B fun v => readKey (r v) :=
  option_term h (hr.leftPart h) ((hr.rightPart h).num h)

/-- Construct all four tables over the set of keys. The option graph of
a request need not be a genuine enumeration for this construction. -/
theorem table (h : TransitiveZF B) (N : SampleNames S) (mz : z ∈ B) (ml : L ∈ B)
    (mu : U ∈ B) : ∃ T : MenuTable, T.Internal B ∧ Represents N z L U T := by
  obtain ⟨K,mK,eK⟩ := cross_mem h mu h.infinity
  have key (r) (hr : r ∈ U) (i : ℕ) : ZFSet.pair r (nat i) ∈ K :=
    (eK _).mpr ⟨r,hr,_,nat_mem_omega i,rfl⟩
  have unary (P : V → V → Prop)
      (d : Definable B (fun v : Env 1 => P (leftPart (v 0)) (readKey (v 0)))) :
      ∃ A ∈ B, ∀ r ∈ U, ∀ i : ℕ, ZFSet.pair r (nat i) ∈ A ↔ P r (option r i) := by
    obtain ⟨A,ma,ea⟩ := d.separate h mK
    refine ⟨A,ma,fun r hr i => ?_⟩
    rw [ea,and_iff_right (key r hr i),leftPart_pair,readKey_pair]
  have a := (first B 0).leftPart h
  have b := readKey_term h (first B 0)
  obtain ⟨M,mM,eM⟩ := unary (fun r p => p ∈ S.down (mask N z r))
    (b.mem (S.down_term h (mask_term h N mz a)))
  obtain ⟨D,mD,eD⟩ := unary (fun _ p => p ∈ S.down L)
    (b.mem (Term.param (S.down_mem h ml)))
  obtain ⟨R,mR,eR⟩ := unary (Win N)
    ((b.mem (S.down_term h (answer_term h N a))).iff
      (b.mem (S.down_term h (digit_term h N a))))
  obtain ⟨C,mC,eC⟩ := relation_set h mK mK (R := fun x y => S.Overlap (readKey x) (readKey y))
    (S.overlap_def h (readKey_term h (first B 1)) (readKey_term h (first B 0).weaken))
  refine ⟨⟨C,M,D,R⟩,⟨mC,mM,mD,mR⟩,⟨?_,eM,eD,eR⟩⟩
  intro r hr t ht i j
  rw [eC,← readKey_pair r i,← readKey_pair t j]
  constructor
  · rintro ⟨x,_,y,_,e,eq⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact e
  · exact fun e => ⟨_,key r hr i,_,key t ht j,e,rfl⟩

end Idempotent_Ultrafilters.Universe.Sample.Card
