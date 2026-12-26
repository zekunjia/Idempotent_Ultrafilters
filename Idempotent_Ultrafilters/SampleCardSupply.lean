module

public import Idempotent_Ultrafilters.SampleCardTable
public import Idempotent_Ultrafilters.SampleCardGood

/-! # A ground supply of simultaneous decisions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Sample.Card

open ForcingName Set

variable {B W : Set V} {I : Type} [Preorder I] {S : Site B I} {N : SampleNames S} {z L U r : V}

theorem ready_def (h : TransitiveZF B) (N : SampleNames S) (mz : z ∈ B) (ml : L ∈ B)
    {k : ℕ} {r p : Env k → V} (hr : Term B r) (hp : Term B p) :
    Definable B fun v => Ready N z L (r v) (p v) :=
  (S.settled_def h (mask_term h N mz hr) hp).and
    ((S.settled_def h (Term.param ml) hp).and ((S.settled_def h (answer_term h N hr) hp).and
    (S.settled_def h (digit_term h N hr) hp)))

theorem good_def (h : TransitiveZF B) (N : SampleNames S) (mz : z ∈ B) (ml : L ∈ B)
    {k : ℕ} {r : Env k → V} (hr : Term B r) : Definable B fun v => Good N z L (r v) := by
  apply (((hr.leftPart h).leftPart h).mem (Term.param N.labels_mem)).and
  apply ((((hr.rightPart h).leftPart h).leftPart h).mem (Term.param N.labels_mem)).and
  apply (offered_def h S hr).and
  apply allNat h
  exact ready_def h N mz ml hr.weaken (option_term h hr.weaken ((first B k).num h))

theorem Ready.mono {p q : I} (e : Ready N z L r (S.code p)) (le : q ≤ p) :
    Ready N z L r (S.code q) :=
  ⟨S.settled_mono le e.1,S.settled_mono le e.2.1,S.settled_mono le e.2.2.1,
    S.settled_mono le e.2.2.2⟩

theorem ready_options [Nonempty I] (h : TransitiveZF B) (hc : InternalChoice B)
    (ccc : ∀ A, S.MaximalFamily A → SmallSet B (S.labels A))
    (N : SampleNames S) (mz : z ∈ B) (ml : L ∈ B) (mr : r ∈ B)
    {t : V} (mt : t ∈ B) (den : Dense {p | S.code p ∈ t}) :
    ∃ p : ℕ → I, omegaGraph (fun k => S.code (p k)) ∈ B ∧
      (∀ i, Ready N z L r (S.code (p i)) ∧ S.code (p i) ∈ t) ∧
      ∀ q, ∃ i, Site.Together q (p i) := by
  let d := {p | Ready N z L r (S.code p) ∧ S.code p ∈ t}
  obtain ⟨A,ma,ea⟩ := ((ready_def h N mz ml (Term.param mr) (first B 0)).and
    ((first B 0).mem (Term.param mt))).separate h S.inside
  have code : S.Coded (fun p => p ∈ d) := ⟨A,ma,fun p =>
    ((ea _).trans (and_iff_right (S.point p))).symm⟩
  apply S.options h hc ccc code
  intro p
  obtain ⟨q,hq,qp⟩ := ready_dense N z L r p
  obtain ⟨s,hs,sq⟩ := den q
  exact ⟨s,⟨Ready.mono hq sq,hs⟩,sq.trans qp⟩

theorem supply [Nonempty I] (h : TransitiveZF B) (hc : InternalChoice B)
    (ccc : ∀ A, S.MaximalFamily A → SmallSet B (S.labels A))
    (N : SampleNames S) (mz : z ∈ B) (ml : L ∈ B) :
    ∃ U ∈ B, (∀ r ∈ U, Good N z L r) ∧ Supply N U := by
  obtain ⟨P,mp,ep⟩ := pack_bound h S N.labels_mem
  obtain ⟨U,mu,eu⟩ := (good_def h N mz ml (first B 0)).separate h mp
  refine ⟨U,mu,fun r mr => ((eu _).mp mr).2,?_⟩
  intro a ha i b hb m t mt den
  have init : pack a i b m ∅ ∈ B := by
    have t : Term B (fun _ : Env 0 => pack a i b m ∅) :=
      ((Term.param (h.transitive N.labels_mem ha)).pair (Term.param (nat_mem_model h i)) h).pair
        (((Term.param (h.transitive N.labels_mem hb)).pair
          (Term.param (nat_mem_model h m)) h).pair (Term.param h.empty) h) h
    exact t.closed Fin.elim0 (fun j => Fin.elim0 j)
  obtain ⟨p,hp,tests,cover⟩ := ready_options h hc ccc N mz ml init mt den
  let r := pack a i b m (omegaGraph (fun k => S.code (p k)))
  have lab : label r = a := by simp [r,label,pack]
  have pi : pos r = i := by simp [r,pos,pack]
  have na : name r = b := by simp [r,name,pack]
  have co : col r = m := by simp [r,col,pack]
  have key (k) : option r k = S.code (p k) := by simp [r,option,graph,pack]
  refine ⟨r,(eu r).mpr ⟨ep _ ha i _ hb m p hp,?_⟩,lab,pi,na,co,fun k => ?_⟩
  · refine ⟨lab.symm ▸ ha,na.symm ▸ hb,⟨fun k => (key k).symm ▸ S.point (p k),?_⟩,?_⟩
    · intro x hx
      obtain ⟨q,rfl⟩ := (S.elements _).mp hx
      obtain ⟨k,hk⟩ := cover q
      exact ⟨k,by rw [key]; exact (S.overlap_iff _ _).mpr hk⟩
    · intro k
      rw [key]
      simpa only [Ready,mask,digit,answer,pos,col,name,r,pack,leftPart_pair,rightPart_pair]
        using (tests k).1
  · rw [key]
    exact (tests k).2

end Idempotent_Ultrafilters.Universe.Sample.Card
