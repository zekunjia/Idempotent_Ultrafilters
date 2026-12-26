module

public import Idempotent_Ultrafilters.OrderSiteBase

/-! # The internal forcing site of partial well-orders -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName Hierarchy

variable {M : Set V} {A : V} {k : ℕ} {b r s : Env k → V}

/-- The order axioms only quantify over the domain and the ambient
model. In particular the least-element clause is internal. -/
theorem index_def (h : TransitiveZF M) (hb : Term M b) (hr : Term M r) :
    Definable M (fun v => IndexOrder M (b v) (r v)) := by
  have anti : Definable M (fun v =>
      ∀ x ∈ b v, ∀ y ∈ b v, ZFSet.pair x y ∈ r v → ZFSet.pair y x ∈ r v → x = y) := by
    apply Tower.ball h hb
    apply Tower.ball h hb.weaken
    let x := (first M k).weaken
    let y := first M (k+1)
    let t := hr.weaken.weaken
    exact (t.relation x y h).imp ((t.relation y x h).imp (x.eq y))
  have trans : Definable M (fun v =>
      ∀ x ∈ b v, ∀ y ∈ b v, ∀ z ∈ b v, ZFSet.pair x y ∈ r v →
        ZFSet.pair y z ∈ r v → ZFSet.pair x z ∈ r v) := by
    apply Tower.ball h hb
    apply Tower.ball h hb.weaken
    apply Tower.ball h hb.weaken.weaken
    let x := (first M k).weaken.weaken
    let y := (first M (k+1)).weaken
    let z := first M (k+2)
    let t := hr.weaken.weaken.weaken
    exact (t.relation x y h).imp ((t.relation y z h).imp (t.relation x z h))
  have least : Definable M (fun v =>
      ∀ C ∈ M, C ⊆ b v → (∃ x, x ∈ C) → ∃ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ r v) := by
    apply allValue
    let c := first M k
    apply (Tower.sub h c hb.weaken).imp
    apply (Tower.nonempty h c).imp
    apply Tower.bex h c
    apply Tower.ball h c.weaken
    exact hr.weaken.weaken.weaken.relation (first M (k+1)).weaken (first M (k+2)) h
  exact (anti.and (trans.and least)).congr fun _ _ =>
    ⟨fun e => ⟨e.1,e.2.1,e.2.2⟩,fun e => ⟨e.antisymm,e.trans,e.least⟩⟩

theorem valid_def (h : TransitiveZF M) (ha : A ∈ M) (hr : Term M r) :
    Definable M (fun v => Valid M A (r v)) := by
  unfold Valid
  apply exValue
  let u := first M k
  apply (Tower.sub h u (Term.param ha)).and
  apply (index_def h u hr.weaken).and
  apply Tower.ball h hr.weaken
  apply Tower.bex h u.weaken
  apply Tower.bex h u.weaken.weaken
  exact (first M (k+1)).weaken.weaken.eq ((first M (k+2)).weaken.pair (first M (k+3)) h)

/-- A pair belonging to an internal set has both coordinates in the model,
so the unrestricted external definition is first-order there. -/
theorem ends_def (h : TransitiveZF M) (hr : Term M r) (hs : Term M s) :
    Definable M (fun v => Ends (r v) (s v)) := by
  have d : Definable M (fun v => ∀ x ∈ M, ∀ y ∈ M,
      ZFSet.pair y y ∈ s v → ZFSet.pair x y ∈ r v → ZFSet.pair x y ∈ s v) := by
    apply allValue
    apply allValue
    let x := (first M k).weaken
    let y := first M (k+1)
    exact (hs.weaken.weaken.relation y y h).imp
      ((hr.weaken.weaken.relation x y h).imp (hs.weaken.weaken.relation x y h))
  apply ((Tower.sub h hs hr).and d).congr
  intro v hv
  refine ⟨fun e => ⟨e.1,?_⟩,fun e => ⟨e.1,fun x _ y _ => e.2 x y⟩⟩
  intro x y hy hxy
  obtain ⟨hx',hy'⟩ := descend_pair h (hr.closed v hv) hxy
  exact e.2 x hx' y hy' hy hxy

def carrier (M : Set V) (A : V) :=
  ZFSet.sep (fun L => L ∈ M ∧ Valid M A L) (ZFSet.powerset (ZFSet.prod A A))

theorem mem_carrier {L : V} : L ∈ carrier M A ↔ L ∈ M ∧ Valid M A L := by
  rw [carrier,ZFSet.mem_sep,ZFSet.mem_powerset]
  exact and_iff_right_of_imp fun e => e.2.bound

theorem carrier_mem (h : TransitiveZF M) (ha : A ∈ M) : carrier M A ∈ M := by
  obtain ⟨B,hb,he⟩ := cross_mem h ha ha
  have eq : B = ZFSet.prod A A := by
    apply ZFSet.ext
    intro z
    rw [he,ZFSet.mem_prod]
    exact exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => eq_comm
  subst B
  obtain ⟨D,hd,hp⟩ := h.power _ hb
  obtain ⟨U,hu,he'⟩ := (valid_def h ha (first M 0)).separate h hd
  have e : U = carrier M A := by
    apply ZFSet.ext
    intro z
    rw [he',hp,mem_carrier]
    exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,g.2.bound⟩,g.2⟩⟩
  rwa [← e]

noncomputable def site (h : TransitiveZF M) (ha : A ∈ M) : Site M (P M A) where
  carrier := carrier M A
  code := P.val
  inj := fun _ _ e => P.ext e
  inside := carrier_mem h ha
  elements z := mem_carrier.trans
    ⟨fun e => ⟨P.mk z e,P.val_mk _ _⟩,fun ⟨p,he⟩ => he ▸ p.property⟩
  refines := Ends
  law _ _ := Iff.rfl
  test := fun hp hq => ends_def h hp hq

@[simp] theorem site_code (h : TransitiveZF M) (ha : A ∈ M) (p : P M A) :
    (site h ha).code p = p.val := rfl

end Idempotent_Ultrafilters.Universe.OrderSite
