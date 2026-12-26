module

public import Idempotent_Ultrafilters.CollapseBits

/-! # One reading table for different collapse spaces -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Collapse

variable {D : Set V} {K a R : V}

def Reads (a R : V) {K : V} (G : Set (P K)) (i : V) :=
  ∃ p ∈ G, (∀ z ∈ (decode K p).val, Row a z) ∧ i ∈ ZFSet.omega ∧
    ZFSet.pair (decode K p).val i ∈ R

theorem read_name (h : TransitiveZF M) (hk : K ∈ M) (ha : a ∈ M) (hr : R ∈ M) :
    ∃ c ∈ M, ∀ G : Set (P K), G.Nonempty →
      ∀ i : V, i ∈ (site h hk).value G c ↔ Reads a R G i := by
  let S := site h hk
  obtain ⟨B,hb,eb⟩ := (S.standard_term h (first M 0)).image h h.infinity
  let T (p z : V) := (∀ u ∈ p, Row a u) ∧ ∃ i ∈ ZFSet.omega, ZFSet.pair p i ∈ R ∧
    S.standard i = z
  have d : Definable M (fun v : Env 2 => T (v 0) (v 1)) := by
    have p := first M 1
    unfold T
    apply Definable.and
    · apply Tower.ball h p
      exact row_def h ha (first M 2)
    · apply Tower.bex h (Term.param h.infinity)
      exact ((Term.param hr).relation p.weaken (first M 2) h).and
        ((S.standard_term h (first M 2)).eq (first M 0).weaken.weaken)
  obtain ⟨c,hc,ec⟩ := relation_set h S.inside hb d
  refine ⟨c,hc,?_⟩
  intro G hg i
  rw [S.mem_value]
  constructor
  · rintro ⟨p,hp,y,hy,rfl⟩
    obtain ⟨u,_,z,_,⟨e,j,hj,f,rfl⟩,eq⟩ := (ec _).mp hy
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    rw [S.standard_value hg]
    exact ⟨p,hp,e,hj,f⟩
  · rintro ⟨p,hp,e,hi,hr'⟩
    refine ⟨p,hp,_,(ec _).mpr ⟨_,S.point p,S.standard i,?_,⟨e,i,hi,hr',rfl⟩,rfl⟩,
      S.standard_value hg _⟩
    exact (eb _).mpr ⟨i,hi,rfl⟩

theorem trace_read {G : Set (P K)} (i : V) : Reads a R (trace a G) i ↔ Reads a R G i := by
  constructor
  · rintro ⟨p,⟨q,hq,e⟩,hs,hi,hp⟩
    exact ⟨q,hq,by rwa [← e],hi,by rwa [← e]⟩
  · rintro ⟨q,hq,hs,hi,he⟩
    obtain ⟨p,e⟩ := (supported q rfl).mp hs
    exact ⟨p,⟨q,hq,e⟩,(decode a p).row,hi,by rwa [e]⟩

theorem real_stage (e : InaccessibleCut M D K) (h : TransitiveZF M) (hc : InternalChoice M)
    {G : Set (P K)} (hg : (site h e.height).GroundGeneric G) {A : Set ℕ}
    (ha : A ∈ reals ((site h e.height).ext G)) :
    ∃ a : V, ∃ h₁ : a ∈ K, A ∈ reals ((site h (h.transitive e.height h₁)).ext (trace a G)) := by
  obtain ⟨a,h₁,B,hb,he⟩ := bit_book e h hc hg ha
  have hm := h.transitive e.height h₁
  have ht := trace_generic h e.height hm (e.ordinal.subset_of_mem h₁) hg
  obtain ⟨c,hc',ec⟩ := read_name h hm hm hb
  refine ⟨a,h₁,((site h hm).mem_ext (trace a G) _).mpr ⟨c,hc',?_⟩⟩
  exact ZFSet.ext fun i =>
    (ec _ ht.1.inhabited i).trans ((trace_read i).trans (he i).symm)

end Collapse

end Idempotent_Ultrafilters.Universe
