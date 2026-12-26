module

public import Idempotent_Ultrafilters.UniverseOrderAbsolute
public import Idempotent_Ultrafilters.UniverseTransitive
public import Idempotent_Ultrafilters.RawSite

/-!
# End extensions of internal well-orders

Conditions are well-orders of subsets of a fixed set. They are coded by
their non-strict graphs, with no extraneous pairs. Their codes are
bounded by the power set of a Cartesian square; shrinking this subtype
provides a small forcing order without changing the codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.OrderSite

open ForcingName

def Valid (M : Set V) (A L : V) :=
  ∃ B ∈ M, B ⊆ A ∧ IndexOrder M B L ∧
    ∀ z ∈ L, ∃ x ∈ B, ∃ y ∈ B, z = ZFSet.pair x y

def Ends (K L : V) :=
  L ⊆ K ∧ ∀ x y : V, ZFSet.pair y y ∈ L → ZFSet.pair x y ∈ K → ZFSet.pair x y ∈ L

variable {M : Set V} {A K L R : V}

theorem Ends.refl (K : V) : Ends K K := ⟨subset_refl _,fun _ _ _ h => h⟩

theorem Ends.trans (hk : Ends K L) (hl : Ends L R) : Ends K R :=
  ⟨fun _ h => hk.1 (hl.1 h),fun x y hy he => hl.2 x y hy (hk.2 x y (hl.1 hy) he)⟩

theorem Valid.bound (hv : Valid M A L) : L ⊆ ZFSet.prod A A := by
  obtain ⟨B,_,hs,_,he⟩ := hv
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := he z hz
  exact ZFSet.pair_mem_prod.mpr ⟨hs hx,hs hy⟩

instance small_valid (M : Set V) (A : V) :
    Small.{0} {L : V // L ∈ M ∧ Valid M A L} := by
  let f : {L : V // L ∈ M ∧ Valid M A L} → ↥(ZFSet.powerset (ZFSet.prod A A)) :=
    fun x => ⟨x.val,ZFSet.mem_powerset.mpr x.property.2.bound⟩
  apply small_of_injective (f := f)
  intro x y e
  have he := congrArg Subtype.val e
  exact Subtype.ext he

def P (M : Set V) (A : V) : Type := Shrink.{0} {L : V // L ∈ M ∧ Valid M A L}

namespace P

noncomputable def repr (p : P M A) : {L : V // L ∈ M ∧ Valid M A L} :=
  (equivShrink.{0} _).symm p

noncomputable def val (p : P M A) : V := p.repr.val

theorem property (p : P M A) : p.val ∈ M ∧ Valid M A p.val := p.repr.property

theorem mem (p : P M A) : p.val ∈ M := p.property.1

theorem valid (p : P M A) : Valid M A p.val := p.property.2

noncomputable def mk (L : V) (hL : L ∈ M ∧ Valid M A L) : P M A :=
  equivShrink.{0} _ ⟨L,hL⟩

@[simp] theorem val_mk (L : V) (hL : L ∈ M ∧ Valid M A L) : (mk L hL).val = L := by
  simp [val,repr,mk]

@[ext] theorem ext {p q : P M A} (e : p.val = q.val) : p = q :=
  (equivShrink.{0} {L : V // L ∈ M ∧ Valid M A L}).symm.injective (Subtype.ext e)

@[simp] theorem mk_val (p : P M A) : mk p.val p.property = p := ext (val_mk _ _)

instance : Preorder (P M A) where
  le p q := Ends p.val q.val
  le_refl p := Ends.refl _
  le_trans _ _ _ h k := Ends.trans h k

theorem le_iff {p q : P M A} : p ≤ q ↔ Ends p.val q.val := Iff.rfl

end P

theorem nonempty (h : TransitiveZF M) (A : V) : Nonempty (P M A) := by
  have he (x : V) (hx : x ∈ (∅ : V)) : False := ZFSet.notMem_empty x hx
  have ho : IndexOrder M ∅ ∅ := by
    refine ⟨fun x hx => (he x hx).elim,fun x hx => (he x hx).elim,?_⟩
    rintro _ _ hs ⟨x,hx⟩
    exact (he x (hs hx)).elim
  exact ⟨P.mk ∅ ⟨h.empty,∅,h.empty,fun _ hx => (he _ hx).elim,ho,fun _ hz => (he _ hz).elim⟩⟩

end Idempotent_Ultrafilters.Universe.OrderSite
