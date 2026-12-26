module

public import Idempotent_Ultrafilters.OrderSite
public import Idempotent_Ultrafilters.UniverseSmall

/-! # Partial well-orders with an internally countable field -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName

def Short (M : Set V) (A L : V) :=
  ∃ B ∈ M, B ⊆ A ∧ IndexOrder M B L ∧
    (∀ z ∈ L, ∃ x ∈ B, ∃ y ∈ B, z = ZFSet.pair x y) ∧ SmallSet M B

abbrev Q (M : Set V) (A : V) := {p : P M A // Short M A p.val}

variable {M : Set V} {A L : V}

theorem Short.valid (hs : Short M A L) : Valid M A L := by
  obtain ⟨B,hb,hsub,ho,hg,_⟩ := hs
  exact ⟨B,hb,hsub,ho,hg⟩

noncomputable def condition (L : V) (hl : L ∈ M) (hs : Short M A L) : Q M A :=
  ⟨P.mk L ⟨hl,hs.valid⟩,by rwa [P.val_mk]⟩

@[simp] theorem condition_code (L : V) (hl : L ∈ M) (hs : Short M A L) :
    (condition L hl hs).val.val = L := P.val_mk _ _

theorem leQ_iff {p q : Q M A} : p ≤ q ↔ Ends p.val.val q.val.val := Iff.rfl

theorem nonemptyQ (h : TransitiveZF M) (A : V) : Nonempty (Q M A) := by
  have he (x : V) (hx : x ∈ (∅ : V)) : False := ZFSet.notMem_empty x hx
  have ho : IndexOrder M ∅ ∅ := by
    refine ⟨fun x hx => (he x hx).elim,fun x hx => (he x hx).elim,?_⟩
    rintro _ _ hs ⟨x,hx⟩
    exact (he x (hs hx)).elim
  exact ⟨condition ∅ h.empty ⟨∅,h.empty,fun _ hx => (he _ hx).elim,ho,
    fun _ hz => (he _ hz).elim,SmallSet.empty h⟩⟩

end Idempotent_Ultrafilters.Universe.OrderSite
