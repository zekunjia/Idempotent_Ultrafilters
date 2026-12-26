module

public import Idempotent_Ultrafilters.CollapsePerm

/-! # The generic graph enumerates each coordinate set -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse
variable {K : V}

theorem extend (p : Condition K) {X y : V} (hx : X ∈ K) (hy : y ∈ X) :
    ∃ q : Condition K, q ≤ p ∧ ∃ i ∈ ZFSet.omega, ZFSet.pair (ZFSet.pair X i) y ∈ q.val := by
  obtain ⟨b,hb⟩ := Block.bound p
  let d := ZFSet.pair X (nat b)
  let z := ZFSet.pair d y
  have no (t : V) : ZFSet.pair d t ∉ p.val := fun e => (lt_irrefl b) (hb X b t e)
  have hf : Functional (insert z p.val) := by
    intro a t u et eu
    rw [ZFSet.mem_insert_iff] at et eu
    rcases et with e|e
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact (ZFSet.pair_inj.mp (eu.resolve_right (no u))).2.symm
    · rcases eu with g|g
      · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp g
        exact (no t e).elim
      · exact p.graph e g
  have hr : ∀ t ∈ insert z p.val, Row K t := by
    intro t ht
    rcases ZFSet.mem_insert_iff.mp ht with rfl|ht'
    · exact ⟨X,hx,_,nat_mem_omega b,y,hy,rfl⟩
    · exact p.row _ ht'
  refine ⟨⟨insert z p.val,FiniteV.insert p.fin z,hf,hr⟩,?_,_,nat_mem_omega b,ZFSet.mem_insert _ _⟩
  exact fun _ ht => ZFSet.mem_insert_iff.mpr (Or.inr ht)

theorem hit (h : TransitiveZF M) (hk : K ∈ M) {G : Set (P K)}
    (hg : (site h hk).GroundGeneric G) {X y : V} (hx : X ∈ K) (hy : y ∈ X) :
    ∃ p ∈ G, ∃ i ∈ ZFSet.omega, ZFSet.pair (ZFSet.pair X i) y ∈ (decode K p).val := by
  have hm := h.transitive hk hx
  have test : Definable M (fun v : Env 1 => ∃ i ∈ ZFSet.omega,
      ZFSet.pair (ZFSet.pair X i) y ∈ v 0) := by
    apply Tower.bex h (Term.param h.infinity)
    exact (first M 0).weaken.relation ((Term.param hm).pair (first M 1) h)
      (Term.param (h.transitive hm hy)) h
  obtain ⟨B,hb,eb⟩ := test.separate h (site h hk).inside
  have d : Dense {p | (site h hk).code p ∈ B} := by
    intro p
    obtain ⟨q,hq,e⟩ := extend (decode K p) hx hy
    let r := (decode K).symm q
    have eq : decode K r = q := (decode K).apply_symm_apply q
    refine ⟨r,(eb _).mpr ⟨(site h hk).point _,?_⟩,?_⟩
    · change ∃ i ∈ ZFSet.omega, ZFSet.pair (ZFSet.pair X i) y ∈ (decode K r).val
      rwa [eq]
    · change decode K r ≤ decode K p
      rwa [eq]
  obtain ⟨p,hp,e⟩ := hg.2 _ hb d
  exact ⟨p,hp,((eb _).mp e).2⟩

end Collapse

end Idempotent_Ultrafilters.Universe
