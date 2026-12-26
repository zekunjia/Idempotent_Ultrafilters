module

public import Idempotent_Ultrafilters.TransferExtraStage
public import Idempotent_Ultrafilters.StrongConverse
public import Idempotent_Ultrafilters.StrongSize

/-! # Bounded codes for small subsets and pairs of parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N W D : Set V} {K a b X Y : V}

/-- An inner covering map gives a code for each subset in an outer model.
The subset is recoverable in any other transitive model containing both
the original parameters and the code. -/
theorem BelowSize.subset_code (s : BelowSize M K a) (mk : K ∈ M)
    (hn : TransitiveZF N) (mn : M ⊆ N) (mx : X ∈ N) (sx : X ⊆ a) :
    ∃ d ∈ K, ∃ c ∈ N, c ⊆ d ∧
      ∀ U : Set V, TransitiveZF U → M ⊆ U → c ∈ U → X ∈ U := by
  obtain ⟨d,dk,f,mf,fn,cov⟩ := s
  obtain ⟨c,mc,eq⟩ := (((Term.param (mn mf)).app (first N 0) hn (fun _ _ => fn)).mem
    (Term.param mx)).separate hn (hn.transitive (mn mk) dk)
  refine ⟨d,dk,c,mc,fun i hi => ((eq i).mp hi).1,?_⟩
  intro U hu su cu
  obtain ⟨r,mr,er⟩ := ((Term.param (su mf)).app (first U 0) hu (fun _ _ => fn)).image hu cu
  have : r = X := by
    ext x
    rw [er]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ((eq i).mp hi).2
    · intro hx
      obtain ⟨i,hi,hit⟩ := cov x (sx hx)
      exact ⟨i,(eq i).mpr ⟨hi,(fn.apply_eq hit).symm ▸ hx⟩,fn.apply_eq hit⟩
  exact this ▸ mr

theorem InaccessibleCut.pair_code (e : InaccessibleCut M D K) (h : TransitiveZF M)
    (hc : InternalChoice M) (hn : TransitiveZF N) (mn : M ⊆ N)
    (ak : a ∈ K) (bk : b ∈ K) (mx : X ∈ N) (sx : X ⊆ a) (my : Y ∈ N) (sy : Y ⊆ b) :
    ∃ d ∈ K, ∃ c ∈ N, c ⊆ d ∧
      ∀ U : Set V, TransitiveZF U → M ⊆ U → c ∈ U → X ∈ U ∧ Y ∈ U := by
  obtain ⟨l,lk,al,bl⟩ := Collapse.common_bound e ak bk
  have lim := e.strongLimit h hc
  obtain ⟨T,_,st,cov⟩ := lim.product h lim.infinite lk
  obtain ⟨p,mp,ep⟩ :=
    ((Term.param (nat_mem_model hn 0)).pair (first N 0) hn).image hn mx
  obtain ⟨q,mq,eq⟩ :=
    ((Term.param (nat_mem_model hn 1)).pair (first N 0) hn).image hn my
  have m : p ∪ q ∈ N := ((Term.param mp).join (Term.param mq) hn).closed
    Fin.elim0 (fun i => Fin.elim0 i)
  have sub : p ∪ q ⊆ T := by
    intro z hz
    rcases ZFSet.mem_union.mp hz with hp|hq
    · obtain ⟨x,hx,rfl⟩ := (ep z).mp hp
      exact cov _ (nat_mem_omega 0) _ (al (sx hx))
    · obtain ⟨y,hy,rfl⟩ := (eq z).mp hq
      exact cov _ (nat_mem_omega 1) _ (bl (sy hy))
  obtain ⟨d,dk,c,mc,sc,read⟩ := st.subset_code e.height hn mn m sub
  refine ⟨d,dk,c,mc,sc,fun U hu su cu => ?_⟩
  have both := read U hu su cu
  have sep (i : ℕ) (Z : V) (sz : Z ⊆ l)
      (out : ∀ t, ZFSet.pair (nat i) t ∈ p ∪ q ↔ t ∈ Z) : Z ∈ U := by
    obtain ⟨B,mB,hB⟩ := ((Term.param both).relation (Term.param (nat_mem_model hu i))
      (first U 0) hu).separate hu (su (h.transitive e.height lk))
    have : B = Z := by
      ext u
      rw [hB]
      exact ⟨fun v => (out u).mp v.2,fun v => ⟨sz v,(out u).mpr v⟩⟩
    exact this ▸ mB
  exact ⟨sep 0 X (fun _ hx => al (sx hx)) (fun t => by
    simp [ZFSet.mem_union,ep,eq,ZFSet.pair_inj,nat_inj.eq_iff]),
    sep 1 Y (fun _ hy => bl (sy hy)) (fun t => by
      simp [ZFSet.mem_union,ep,eq,ZFSet.pair_inj,nat_inj.eq_iff])⟩

end Idempotent_Ultrafilters.Universe
