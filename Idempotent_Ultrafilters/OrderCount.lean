module

public import Idempotent_Ultrafilters.OrderCountBase

/-! # The internal site of countable partial well-orders -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName Hierarchy

variable {M : Set V} {A : V}

theorem short_def (h : TransitiveZF M) (ha : A ∈ M) {k : ℕ} {r : Env k → V}
    (hr : Term M r) : Definable M (fun v => Short M A (r v)) := by
  unfold Short
  apply exValue
  let b := first M k
  apply (Tower.sub h b (Term.param ha)).and
  apply (index_def h b hr.weaken).and
  refine Definable.and ?_ (small_def h b)
  apply Tower.ball h hr.weaken
  apply Tower.bex h b.weaken
  apply Tower.bex h b.weaken.weaken
  exact (first M (k+1)).weaken.weaken.eq ((first M (k+2)).weaken.pair (first M (k+3)) h)

def countCarrier (M : Set V) (A : V) := ZFSet.sep (Short M A) (carrier M A)

theorem mem_countCarrier {L : V} : L ∈ countCarrier M A ↔ L ∈ M ∧ Short M A L := by
  rw [countCarrier,ZFSet.mem_sep,mem_carrier]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.valid⟩,e.2⟩⟩

theorem countCarrier_mem (h : TransitiveZF M) (ha : A ∈ M) : countCarrier M A ∈ M := by
  obtain ⟨t,ht,he⟩ := (short_def h ha (first M 0)).separate h (carrier_mem h ha)
  have eq : t = countCarrier M A := ZFSet.ext fun z => (he z).trans ZFSet.mem_sep.symm
  rwa [← eq]

noncomputable def countSite (h : TransitiveZF M) (ha : A ∈ M) : Site M (Q M A) where
  carrier := countCarrier M A
  code p := p.val.val
  inj := fun _ _ e => Subtype.ext (P.ext e)
  inside := countCarrier_mem h ha
  elements z := mem_countCarrier.trans
    ⟨fun e => ⟨condition z e.1 e.2,condition_code _ _ _⟩,
      fun ⟨p,he⟩ => he ▸ ⟨p.val.mem,p.property⟩⟩
  refines := Ends
  law _ _ := Iff.rfl
  test := fun hp hq => ends_def h hp hq

@[simp] theorem countSite_code (h : TransitiveZF M) (ha : A ∈ M) (p : Q M A) :
    (countSite h ha).code p = p.val.val := rfl

end Idempotent_Ultrafilters.Universe.OrderSite
