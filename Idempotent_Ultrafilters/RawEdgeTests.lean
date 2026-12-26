module

public import Idempotent_Ultrafilters.RawLocal

/-! # Definable tests on edges of coded names -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)


open ForcingName.Assertion

theorem flip_equal {x y : V} {p : P} (he : S.equal p x y) : S.equal p y x := by
  induction x using wf.induction generalizing y p with
  | h x ih =>
    obtain ⟨hl,hr⟩ := (S.equal_iff x y p).mp he
    apply (S.equal_iff y x p).mpr
    constructor
    · intro j q hq hj
      obtain ⟨r,e,i,hi,hh⟩ := hr j q hq hj
      exact ⟨r,e,i,hi,ih _ (S.descending i) hh⟩
    · intro i q hq hi
      obtain ⟨r,e,j,hj,hh⟩ := hl i q hq hi
      exact ⟨r,e,j,hj,ih _ (S.descending i) hh⟩

def enabled (p a : V) := ∀ q ∈ S.carrier, S.refines q p →
    ∃ r ∈ S.carrier, S.refines r q ∧ S.refines r a

theorem enabled_def (h : TransitiveZF M) {k : ℕ} {p a : Env k → V}
    (hp : Term M p) (ha : Term M a) : Definable M fun v => S.enabled (p v) (a v) := by
  unfold enabled
  apply Tower.ball h (Term.param S.inside)
  have q := first M k
  apply (S.test q hp.weaken).imp
  apply Tower.bex h (Term.param S.inside)
  have r := first M (k+1)
  exact (S.test r q.weaken).and (S.test r ha.weaken.weaken)

theorem enabled_iff (p a : P) :
    S.enabled (S.code p) (S.code a) ↔ (gate a).forces p := by
  constructor
  · intro he q hq
    obtain ⟨r,hr,e,f⟩ := he _ (S.point q) ((S.law q p).mpr hq)
    obtain ⟨r,rfl⟩ := (S.elements _).mp hr
    exact ⟨r,(S.law _ _).mp e,(S.law _ _).mp f⟩
  · intro he q hq e
    obtain ⟨q,rfl⟩ := (S.elements _).mp hq
    obtain ⟨r,hr,f⟩ := he q ((S.law _ _).mp e)
    exact ⟨_,S.point r,(S.law _ _).mpr hr,(S.law _ _).mpr f⟩

theorem coded_edges (h : TransitiveZF M) {x : V} (hx : x ∈ M)
    {F : P → S.Edges x → Prop} {R : V → V → V → Prop}
    (hd : Definable M fun v : Env 3 => R (v 2) (v 1) (v 0))
    (he : ∀ p i, F p i ↔ R (S.code p) (S.code i.1) (S.target i)) :
    S.Coded (fun p => ∃ i, F p i) := by
  apply S.coded_of_def h (R := fun p =>
    ∃ a ∈ S.carrier, ∃ z ∈ subs x, ZFSet.pair a z ∈ x ∧ R p a z)
  · apply Tower.bex h (Term.param S.inside)
    apply Tower.bex h (Term.param (h.unions _ (h.unions _ hx)))
    exact (((first M 1).weaken.pair (first M 2) h).mem (Term.param hx)).and hd
  · intro p
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨_,S.point i.1,_,child (S.edge i),S.edge i,(he p i).mp hi⟩
    · rintro ⟨a,ha,z,_,hz,hr⟩
      obtain ⟨a,rfl⟩ := (S.elements _).mp ha
      obtain ⟨i,rfl,rfl⟩ := S.get hz
      exact ⟨i,(he p i).mpr hr⟩

theorem local_witness (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    {F : S.Edges y → Assertion P} (hf : ∀ i, S.Local (F i))
    (he : ∀ p i, (F i).forces p ↔ S.equal p x (S.target i)) :
    S.Local (Assertion.any fun i : S.Edges y => (gate i.1).both (F i)) := by
  apply S.local_any h (fun i => S.local_both h (S.local_gate h i.1) (hf i))
  apply S.coded_edges h hy (R := fun p a z => S.enabled p a ∧ S.certified p x z)
  · have p := Term.var M (2 : Fin 3)
    exact (S.enabled_def h p (Term.var M 1)).and
      (S.certified_def h p (Term.param hx) (first M 2))
  · intro p i
    rw [forces_both,S.enabled_iff,he]
    exact and_congr_right fun _ => ((S.atoms h).eq p _ hx _
      (child_inside h hy (S.edge i))).symm

theorem double_neg {A : Assertion P} {p : P} : A.neg.neg.forces p ↔ A.forces p := by
  simp only [forces_neg,not_forall,exists_prop,not_not]
  exact ⟨A.regular p,fun ha q hq => ⟨q,le_rfl,A.stronger hq ha⟩⟩

theorem local_side (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    {F : S.Edges x → Assertion P} (hf : ∀ i, S.Local (F i))
    (he : ∀ p i, (F i).forces p ↔
      ((S.unpack (S.target i)).membership (S.unpack y)).forces p) :
    S.Local (Assertion.all fun i : S.Edges x => (gate i.1).imp (F i)) := by
  apply S.local_all h (fun i => S.local_imp h (S.local_gate h i.1) (hf i))
  apply S.coded_edges h hx (R := fun p a z => S.enabled p a ∧
    ∀ q ∈ S.carrier, S.refines q p → ¬ S.memberAt q z y)
  · have p := Term.var M (2 : Fin 3)
    apply (S.enabled_def h p (Term.var M 1)).and
    apply Tower.ball h (Term.param S.inside)
    have q := first M 3
    exact (S.test q p.weaken).imp
      (S.memberAt_def h q (first M 2).weaken (Term.param hy)).neg
  · intro p i
    rw [imp,double_neg,forces_both,forces_neg,S.enabled_iff]
    have e (q : P) := (he q i).trans
      (S.member_iff h (child_inside h hx (S.edge i)) hy q).symm
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro hn q hq r hmem
      obtain ⟨q,rfl⟩ := (S.elements _).mp hq
      exact hn q ((S.law _ _).mp r) ((e q).mpr hmem)
    · exact fun hn q hq hmem => hn _ (S.point q) ((S.law _ _).mpr hq) ((e q).mp hmem)

theorem local_half (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    {F : S.Edges x → S.Edges y → Assertion P} (hf : ∀ i j, S.Local (F i j))
    (he : ∀ p i j, (F i j).forces p ↔ S.equal p (S.target i) (S.target j)) :
    S.Local (Assertion.all fun i : S.Edges x => (gate i.1).imp
      (Assertion.any fun j : S.Edges y => (gate j.1).both (F i j))) := by
  apply S.local_side h hx hy
  · intro i
    exact S.local_witness h (child_inside h hx (S.edge i)) hy (hf i) (fun p => he p i)
  · intro p i
    rw [S.unpack_eq y,Name.membership,forces_any,forces_any]
    simp only [forces_both,he,equal]

theorem local_equality (h : TransitiveZF M) (x : V) (hx : x ∈ M) (y : V) (hy : y ∈ M) :
    S.Local ((S.unpack x).equality (S.unpack y)) := by
  induction x using wf.induction generalizing y with
  | h x ih =>
    have sub (i : S.Edges x) (j : S.Edges y) :=
      ih _ (S.descending i) (child_inside h hx (S.edge i)) _ (child_inside h hy (S.edge j))
    rw [S.unpack_eq x,S.unpack_eq y,Name.equality]
    apply S.local_both h
    · exact S.local_half h hx hy sub (fun _ _ _ => Iff.rfl)
    · exact S.local_half h hy hx (fun j i => sub i j)
        (fun _ _ _ => ⟨S.flip_equal,S.flip_equal⟩)

theorem local_membership (h : TransitiveZF M) (x : V) (hx : x ∈ M) (y : V) (hy : y ∈ M) :
    S.Local ((S.unpack x).membership (S.unpack y)) := by
  rw [S.unpack_eq y,Name.membership]
  exact S.local_witness h hx hy (fun i => S.local_equality h x hx _
    (child_inside h hy (S.edge i))) (fun _ _ => Iff.rfl)

end Idempotent_Ultrafilters.Universe.Site
