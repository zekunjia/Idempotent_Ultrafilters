module

public import Idempotent_Ultrafilters.SampleCardGood
public import Idempotent_Ultrafilters.SampleBoard
public import Idempotent_Ultrafilters.UniverseSmallUnion

/-! # An aligned list meeting all the requests of an indexed board -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {U : V}

private def Fills (d : Board N) (U : V) (i : ℕ) (r : V) : Prop :=
  r ∈ U ∧ label r = d.label i ∧ pos r = i ∧
  (∀ j m, i = Bases.cell j m → name r = d.label j ∧ col r = m) ∧
  ∀ k, option r k ∈ d.tests i ∧ option r k ∈ S.carrier

private theorem fills_def (hw : TransitiveZF W) (below : B ⊆ W)
    (hu : U ∈ B) {d : Board N} (ix : d.Indexed W) :
    Definable W (fun v : Env 2 => Fills d U (num (v 0)) (v 1)) := by
  have r := Term.var W (1 : Fin 2)
  have i := (first W 1).num hw
  have a := r.leftPart hw
  have b := (r.rightPart hw).leftPart hw
  unfold Fills
  apply (r.mem (Term.param (below hu))).and
  apply ((a.leftPart hw).eq (Diagonal.term hw ix.2.1 i)).and
  apply ((((a.rightPart hw).num hw).eq i).congr fun _ _ => nat_inj.eq_iff).and
  apply Definable.and
  · apply allNat hw
    apply allNat hw
    have j := ((first W 2).num hw).lift
    have m := (first W 3).num hw
    apply ((i.lift.lift.eq (numbered hw j m)).congr fun _ _ => nat_inj.eq_iff).imp
    exact ((b.weaken.weaken.leftPart hw).eq (Diagonal.term hw ix.2.1 j)).and
      ((((b.weaken.weaken.rightPart hw).num hw).eq m).congr fun _ _ => nat_inj.eq_iff)
  · apply allNat hw
    have x := option_term hw r.weaken ((first W 2).num hw)
    exact (x.mem (Diagonal.term hw ix.2.2 i.lift)).and (x.mem (Term.param (below S.inside)))

private theorem fills_total (h : TransitiveZF B) (supply : Supply N U)
    (d : Board N) (i : ℕ) : ∃ r, Fills d U i r := by
  obtain ⟨D,hd,ed⟩ :=
    ((first B 0).mem (Term.param S.inside)).separate h (d.ground i)
  have dense : Dense {p | S.code p ∈ D} := by
    intro p
    obtain ⟨q,hq,qp⟩ := d.dense i p
    exact ⟨q,(ed _).mpr ⟨hq,S.point q⟩,qp⟩
  obtain ⟨a,b,key⟩ : ∃ a b, ∀ j m, i = Bases.cell j m → a = j ∧ b = m := by
    by_cases e : ∃ a b, i = Bases.cell a b
    · obtain ⟨a,b,eq⟩ := e
      exact ⟨a,b,fun _ _ e => Bases.cell_injective (eq.symm.trans e)⟩
    · exact ⟨0,0,fun j m eq => (e ⟨j,m,eq⟩).elim⟩
  obtain ⟨r,hr,lab,idx,nm,cl,o⟩ :=
    supply _ (d.entry i) i _ (d.entry a) b _ hd dense
  refine ⟨r,hr,lab,idx,?_,fun k => (ed _).mp (o k)⟩
  intro j m e
  obtain ⟨rfl,rfl⟩ := key j m e
  exact ⟨nm,cl⟩

/-- Each request secures its own label, the unique row address when one
exists, and a dense test. Restricting that test to the carrier ensures
that refinement of board tests suffices for arbitrary ground dense sets. -/
theorem full (h : TransitiveZF B) (hw : TransitiveZF W) (dc : DependentChoice W)
    (below : B ⊆ W) (hu : U ∈ B) (supply : Supply N U) (d : Board N) (ix : d.Indexed W) :
    ∃ s, omegaGraph s ∈ W ∧ (∀ i, s i ∈ U) ∧ Aligned s ∧ Full N s := by
  have e (i : ℕ) : ∃ r ∈ W, Fills d U i r := by
    obtain ⟨r,hr⟩ := fills_total h supply d i
    exact ⟨r,hw.transitive (below hu) hr.1,hr⟩
  obtain ⟨s,hs,f⟩ := choose_sequence hw dc (P := Fills d U) (fills_def hw below hu ix) e
  refine ⟨s,hs,fun i => (f i).1,⟨fun i => (f i).2.2.1,?_⟩,⟨?_,?_⟩⟩
  · intro j m
    obtain ⟨nm,cl⟩ := (f (Bases.cell j m)).2.2.2.1 j m rfl
    exact ⟨nm.trans (f j).2.1.symm,cl⟩
  · intro a ha
    obtain ⟨i,eq⟩ := d.full a ha
    exact ⟨i,(f i).2.1.trans eq⟩
  · intro t ht dt
    obtain ⟨i,hi⟩ := d.refines t ht dt
    refine ⟨i,?_⟩
    intro k
    obtain ⟨mem,c⟩ := (f i).2.2.2.2 k
    obtain ⟨q,eq⟩ := (S.elements _).mp c
    rw [← eq] at mem ⊢
    exact hi q mem

end Idempotent_Ultrafilters.Universe.Sample.Card
