module

public import Idempotent_Ultrafilters.RelAnalyticRows

/-!
# Limits of bounded projections

A limit of graph codes is single-valued. Support bounds guarantee that
it is total as well: a missing coordinate would require avoiding a
finite set of values on a large set of indices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Analytic

open ForcingName Set

variable {M : Set V} {p : Mixed.Family} {P : Predicate} {X H : Set ℕ}

theorem graph_limit (h : TransitiveZF M) (hp : Mixed.FreeOn (reals M) p)
    (wp : family p ∈ M) (hh : H ∈ p) {z : ℕ → ℕ → ℕ}
    (hz : omegaGraph (fun n => real (codeGraph (z n))) ∈ M)
    (bound : ∀ n, Bounded (H ∩ Iio n) (z n)) :
    ∃ w : ℕ → ℕ, MapCode M w ∧ ∀ i, {n | z n i = w i} ∈ p := by
  obtain ⟨L,hL,neg,pos⟩ := Front.bit_limit h hp wp hz
  have total (k : ℕ) : ∃ b, Bases.cell k b ∈ L := by
    obtain ⟨i,hi,ki⟩ := free_disjoint hp hh (Pure.tail h hp k)
    obtain ⟨j,hj,ij⟩ := free_disjoint hp hh (Pure.tail h hp i)
    by_contra! hn
    have ht := Pure.finite_intersection hp (finite_Iic j)
      (fun b => {n | Bases.cell k b ∉ codeGraph (z n)}) (fun b _ => neg _ (hn b))
    obtain ⟨n,hn',jn⟩ := free_disjoint hp ht (Pure.tail h hp j)
    have le := bound n i ⟨hi,Nat.lt_trans ij jn⟩ j ⟨hj,jn⟩ ij k (Nat.le_of_lt ki)
    exact hn' (z n k) le (cell_mem.mpr rfl)
  choose w hw using total
  have eq : L = codeGraph w := by
    ext b
    constructor
    · intro hb
      obtain ⟨n,hn,_⟩ := free_disjoint hp (pos b hb) hp.univ
      obtain ⟨k,rfl⟩ := hn
      obtain ⟨m,hm,hm'⟩ := free_disjoint hp (pos _ hb) (pos _ (hw k))
      exact cell_mem.mpr ((cell_mem.mp hm').symm.trans (cell_mem.mp hm))
    · rintro ⟨i,rfl⟩
      exact hw i
  refine ⟨w,(graph_iff h).mpr (eq ▸ hL),fun i => ?_⟩
  simpa only [cell_mem] using pos _ (hw i)

private theorem converges (h : TransitiveZF M) (hp : Mixed.FreeOn (reals M) p)
    (wp : family p ∈ M) {U : ℕ → Set ℕ} (hu : omegaGraph (fun n => real (U n)) ∈ M) :
    ∃ A ∈ reals M, ∀ i, {n | i ∈ U n ↔ i ∈ A} ∈ p := by
  obtain ⟨A,ha,neg,pos⟩ := Front.bit_limit h hp wp hu
  refine ⟨A,ha,fun i => ?_⟩
  by_cases hi : i ∈ A
  · simpa only [hi,iff_true] using pos i hi
  · simpa only [hi,iff_false] using neg i hi

theorem extract (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : Mixed.FreeOn (reals M) p) (wp : family p ∈ M)
    (hd : Internal M P) (hcl : PrefixClosed M P) (hx : X ∈ reals M) (hh : H ∈ p)
    (he : ∀ n : ℕ, Compatible M P (Xᶜ ∩ Iio n) (H ∩ Iio n)) :
    ∃ A ∈ reals M, A ⊆ X ∧ ∃ C ∈ p, ∃ w, MapCode M w ∧ P A C w := by
  obtain ⟨B,Y,z,hB,hY,hz,hr⟩ := rows h hc hd hx (hp.subset hh) he
  obtain ⟨A,ha,la⟩ := converges h hp wp hB
  obtain ⟨C,hc',lc⟩ := converges h hp wp hY
  obtain ⟨w,hw,lw⟩ := graph_limit h hp wp hh hz fun n => (hr n).2.2.1
  have sub : A ⊆ X := by
    intro i hi
    obtain ⟨n,hn,hin⟩ := free_disjoint hp (la i) (Pure.tail h hp i)
    exact by_contra fun hx' => (hr n).1 ⟨hx',hin⟩ (hn.mpr hi)
  have sup : H ⊆ C := by
    intro i hi
    obtain ⟨n,hn,hin⟩ := free_disjoint hp (lc i) (Pure.tail h hp i)
    exact hn.mp ((hr n).2.1 ⟨hi,hin⟩)
  refine ⟨A,ha,sub,C,hp.upward hh hc' sup,w,hw,hcl _ ha _ hc' _ hw ?_⟩
  intro k
  have hmatch := Pure.finite_intersection hp (finite_Iio k)
    (fun i => {n | i ∈ B n ↔ i ∈ A} ∩ ({n | i ∈ Y n ↔ i ∈ C} ∩ {n | z n i = w i}))
    (fun i _ => hp.inter (la i) (hp.inter (lc i) (lw i)))
  obtain ⟨n,hn,_⟩ := free_disjoint hp hmatch hp.univ
  exact ⟨B n,pair_value_mem h hB ((pair_mem_omegaGraph (i := n)).mpr rfl),
    Y n,pair_value_mem h hY ((pair_mem_omegaGraph (i := n)).mpr rfl),
    z n,(graph_iff h).mpr (pair_value_mem h hz ((pair_mem_omegaGraph (i := n)).mpr rfl)),
    (hr n).2.2.2,hn⟩

end Idempotent_Ultrafilters.Universe.Rel.Analytic
