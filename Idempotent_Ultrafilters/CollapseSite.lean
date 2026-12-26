module

public import Idempotent_Ultrafilters.CollapseOrder
public import Idempotent_Ultrafilters.SetFinite

/-! # The collapse order is a ground set forcing -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse
variable {K : V}

theorem condition_def (h : TransitiveZF M) (hk : K ∈ M) {k : ℕ}
    {a : Env k → V} (ha : Term M a) :
    Definable M (fun v => ∃ p : Condition K, p.val = a v) := by
  have hr : Definable M (fun v => ∀ z ∈ a v, Row K z) :=
    Tower.ball h ha (fun _ z => Row K z) (row_def h hk (first M k))
  apply ((finiteV_def h ha).and ((functional_def h ha).and hr)).congr
  intro v _
  exact ⟨fun ⟨f,g,r⟩ => ⟨⟨_,f,g,r⟩,rfl⟩,fun ⟨p,e⟩ => e ▸ And.intro p.fin ⟨p.graph,p.row⟩⟩

theorem Condition.mem (h : TransitiveZF M) (hk : K ∈ M) (p : Condition K) : p.val ∈ M := by
  obtain ⟨_,hu,e⟩ := row_bound h hk
  exact finiteV_mem h p.fin fun _ hz => h.transitive hu (e _ (p.row _ hz))

theorem carrier (h : TransitiveZF M) (hk : K ∈ M) :
    ∃ B ∈ M, ∀ z, z ∈ B ↔ ∃ p : Condition K, p.val = z := by
  obtain ⟨U,hu,he⟩ := row_bound h hk
  obtain ⟨D,hd,e⟩ := h.power _ hu
  obtain ⟨B,hb,eb⟩ := (condition_def h hk (first M 0)).separate h hd
  refine ⟨B,hb,fun z => (eb z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨p,rfl⟩
  exact (e _).mpr ⟨p.mem h hk,fun _ hz => he _ (p.row _ hz)⟩

instance small_condition (K : V) : Small.{0} (Condition K) := by
  let D := ZFSet.prod (ZFSet.prod K ZFSet.omega) (ZFSet.sUnion K)
  have bound (p : Condition K) : p.val ⊆ D := by
    intro z hz
    obtain ⟨X,hx,i,hi,y,hy,rfl⟩ := p.row _ hz
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx,hi⟩,
      ZFSet.mem_sUnion.mpr ⟨X,hx,hy⟩⟩
  let f : Condition K → ↥(ZFSet.powerset D) :=
    fun p => ⟨p.val,ZFSet.mem_powerset.mpr (bound p)⟩
  exact small_of_injective (f := f) fun _ _ e => Condition.inj (congrArg Subtype.val e)

def P (K : V) : Type := Shrink.{0} (Condition K)

noncomputable def decode (K : V) : P K ≃ Condition K := (equivShrink.{0} _).symm

noncomputable instance : Preorder (P K) := Preorder.lift (decode K)

noncomputable def iso (K : V) : P K ≃o Condition K :=
  ⟨decode K,Iff.rfl⟩

noncomputable def site (h : TransitiveZF M) (hk : K ∈ M) : Site M (P K) where
  carrier := (carrier h hk).choose
  code p := (decode K p).val
  inj := Condition.inj.comp (decode K).injective
  inside := (carrier h hk).choose_spec.1
  elements z := by
    rw [(carrier h hk).choose_spec.2]
    exact ⟨fun ⟨p,e⟩ => ⟨(decode K).symm p,by simpa using e⟩,fun ⟨p,e⟩ => ⟨decode K p,e⟩⟩
  refines x y := y ⊆ x
  law _ _ := Iff.rfl
  test := by
    intro k f g hf hg
    exact Tower.ball h hg (fun v z => z ∈ f v) ((first M k).mem hf.weaken)

end Collapse

end Idempotent_Ultrafilters.Universe
