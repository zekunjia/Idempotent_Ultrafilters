module

public import Idempotent_Ultrafilters.CollapseRequests
public import Idempotent_Ultrafilters.CutReflection

/-! # Simultaneous reflection of countably many dense families -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse
variable {D : Set V} {K : V}

theorem reflect_dense (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) {R : V} (hr : R ∈ M)
    (ht : ∀ n : ℕ, ∀ p : Condition K, ∃ q : Condition K, q ≤ p ∧ ZFSet.pair (nat n) q.val ∈ R)
    {G : Set (P K)} (hg : (site h e.height).GroundGeneric G) :
    ∃ a ∈ K, ∀ n : ℕ, ∃ p ∈ G, (∀ z ∈ (decode K p).val, Row a z) ∧
      ZFSet.pair (nat n) (decode K p).val ∈ R := by
  obtain ⟨B,hb,eb⟩ := request_book h e.height hr
  obtain ⟨a,ha,hw⟩ := e.reflect h hc hb
  have sub := e.ordinal.subset_of_mem ha
  have hm := h.transitive e.height ha
  refine ⟨a,ha,?_⟩
  intro n
  have hd := (Term.param hr).relation (Term.param (nat_mem_model h n)) (first M 0) h
  obtain ⟨T,ht',et⟩ := hd.separate h (site h hm).inside
  have den (p : Condition a) : ∃ q : Condition a, q ≤ p ∧ q.val ∈ T := by
    let r := Condition.includeRows sub p
    obtain ⟨s,hs,he⟩ := ht n r
    obtain ⟨y,_,hy,hy',_⟩ := hw p n ⟨_,core_condition e s,(eb r n _).mpr ⟨s,rfl,hs,he⟩⟩
    obtain ⟨q,rfl,hq,hr'⟩ := (eb r n _).mp hy
    let t : Condition a := ⟨q.val,q.fin,q.graph,fun _ hz => hy' _ hz (q.row _ hz)⟩
    exact ⟨t,hq,(et _).mpr ⟨((carrier h hm).choose_spec.2 _).mpr ⟨t,rfl⟩,hr'⟩⟩
  obtain ⟨r,⟨p,hp,eq⟩,he⟩ := restricted_dense h e.height hm sub hg ht' den
  refine ⟨p,hp,?_⟩
  rw [← eq]
  exact ⟨(decode a r).row,((et _).mp he).2⟩

end Collapse

end Idempotent_Ultrafilters.Universe
