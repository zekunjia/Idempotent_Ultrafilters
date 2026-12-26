module

public import Idempotent_Ultrafilters.CollapseMarked
public import Idempotent_Ultrafilters.CollapseExtend

/-!
# Boundedness of countable ranges from reflected dense tests

Reflection is needed only for one marked sequence of dense requirements
attached to the chosen name. No assumption on the cardinality of the
ambient ground as seen from outside is used.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Collapse

open ForcingName

variable {M D : Set V} {K x : V} {G : Set (P K)}

namespace Mark

theorem mark_dense (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hx : x ∈ M) (n : ℕ) (p : P K) :
    ∃ q ≤ p, Marked (site h e.height) K x (nat n) (decode K q).val := by
  let S := site h e.height
  by_cases he : ∃ r ≤ p, ∃ y ∈ K, Output S x (nat n) y (S.code r)
  · obtain ⟨r,hr,y,hy,ho⟩ := he
    obtain ⟨hd,hu⟩ := (e.ordinals y).mp hy
    have hs : insert y y ∈ K := (e.ordinals _).mpr
      ⟨insert_mem e.core hd hd,ZFSet.isOrdinal_succ hu⟩
    obtain ⟨s,hsub,hm⟩ := extend (decode K r) hs (ZFSet.mem_insert y y)
    let q := (decode K).symm s
    have eq : decode K q = s := (decode K).apply_symm_apply s
    have hq : q ≤ r := by
      change decode K q ≤ decode K r
      rwa [eq]
    refine ⟨q,hq.trans hr,Or.inl ⟨y,hy,
      output_mono S h hx (h.transitive e.height hy) hq ho,_,hs,?_⟩⟩
    rwa [eq]
  refine ⟨p,le_rfl,Or.inr ?_⟩
  intro c hC hc y hy ho
  obtain ⟨r,rfl⟩ := (S.elements c).mp hC
  exact he ⟨r,(S.law _ _).mp hc,y,hy,ho⟩

theorem dense_graph (e : InaccessibleCut M D K) (h : TransitiveZF M) (hx : x ∈ M) :
    ∃ R ∈ M,
      (∀ n : ℕ, ∀ p : Condition K, ∃ q : Condition K, q ≤ p ∧ ZFSet.pair (nat n) q.val ∈ R) ∧
      ∀ n : ℕ, ∀ p : P K, ZFSet.pair (nat n) (decode K p).val ∈ R ↔
        Marked (site h e.height) K x (nat n) (decode K p).val := by
  obtain ⟨R,hR,he⟩ := build (site h e.height) h e.height hx
  refine ⟨R,hR,?_,he⟩
  intro n p
  obtain ⟨q,hq,hm⟩ := mark_dense e h hx n ((iso K).symm p)
  exact ⟨decode K q,((iso K).le_symm_apply).mp hq,(he n q).mpr hm⟩

end Mark

def Reflected (K : V) (G : Set (P K)) (R : V) :=
  ∃ a ∈ K, ∀ n : ℕ, ∃ p ∈ G, (∀ z ∈ (decode K p).val, Row a z) ∧
    ZFSet.pair (nat n) (decode K p).val ∈ R

theorem bounded_of_reflected (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G)
    (hr : ∀ R ∈ M, (∀ n : ℕ, ∀ p : Condition K, ∃ q : Condition K, q ≤ p ∧
      ZFSet.pair (nat n) q.val ∈ R) → Reflected K G R)
    {f : V} (hm : f ∈ (site h e.height).ext G) (hf : Functional f) :
    ∃ a ∈ K, ∀ n : ℕ, ∀ y ∈ K, ZFSet.pair (nat n) y ∈ f → y ∈ a := by
  let S := site h e.height
  obtain ⟨x,hx,rfl⟩ := (S.mem_ext G _).mp hm
  obtain ⟨R,hR,hD,hTest⟩ := Mark.dense_graph e h hx
  obtain ⟨a,ha,hcut⟩ := hr R hR hD
  refine ⟨a,ha,?_⟩
  intro n y hy hmem
  obtain ⟨p,hp,hrow,hmark⟩ := hcut n
  obtain ⟨X,_,i,_,hi⟩ := Mark.records S h e.height hg hx hf n hy hmem hp
    ((hTest n p).mp hmark)
  obtain ⟨Y,hY,j,_,t,ht,he⟩ := hrow _ hi
  obtain ⟨_,rfl⟩ := ZFSet.pair_inj.mp he
  exact (e.ordinal.mem ha).mem_trans ht hY

/-- Every internally countable subset of the height is bounded, even
when its enumerating graph takes additional values outside the height. -/
theorem small_bounded_of_reflected (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G)
    (hr : ∀ R ∈ M, (∀ n : ℕ, ∀ p : Condition K, ∃ q : Condition K, q ≤ p ∧
      ZFSet.pair (nat n) q.val ∈ R) → Reflected K G R)
    {A : V} (hs : A ⊆ K) (hc : SmallSet ((site h e.height).ext G) A) :
    ∃ a ∈ K, A ⊆ a := by
  obtain ⟨f,hm,hf,he⟩ := hc
  obtain ⟨a,ha,hu⟩ := bounded_of_reflected e h hg hr hm hf
  refine ⟨a,ha,?_⟩
  intro y hy
  obtain ⟨n,hn⟩ := he y hy
  exact hu n y (hs hy) hn

theorem regular_of_reflected (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hg : (site h e.height).GroundGeneric G)
    (hr : ∀ R ∈ M, (∀ n : ℕ, ∀ p : Condition K, ∃ q : Condition K, q ≤ p ∧
      ZFSet.pair (nat n) q.val ∈ R) → Reflected K G R) :
    ¬ SmallSet ((site h e.height).ext G) K := by
  intro hs
  obtain ⟨a,ha,hu⟩ := small_bounded_of_reflected e h hg hr (fun _ e => e) hs
  exact ZFSet.mem_irrefl a (hu ha)

end Idempotent_Ultrafilters.Universe.Collapse
