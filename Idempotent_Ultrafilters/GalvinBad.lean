module

public import Idempotent_Ultrafilters.GalvinDecide

/-! # Finiteness of accepting successors of rejected stems -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Galvin
open Set

variable {F : Mixed.Family} {s Y A B : Set ℕ}

def bad (M : Set V) (F : Mixed.Family) (Y s : Set ℕ) :=
  {j ∈ rest Y s | ¬ Reject M F (insert j s) (rest Y (insert j s))}

theorem bad_term (h : TransitiveZF M) (hf : family F ∈ M) {k : ℕ}
    {a b : Env k → Set ℕ} (ha : RealTerm M a) (hb : RealTerm M b) :
    RealTerm M (fun v => bad M F (a v) (b v)) := by
  have j := (first M k).num h
  have t := insert_term h j hb.weaken
  exact realAbstraction h (fun v i => i ∈ rest (a v) (b v) ∧
      ¬ Reject M F (insert i (b v)) (rest (a v) (insert i (b v))))
    ((FilterTest.digit j (rest_term h ha hb).weaken).and
      (reject_def h hf t (rest_term h ha.weaken t)).neg)

theorem bad_finite (h : TransitiveZF M) (hf : family F ∈ M)
    (hy : Y ∈ reals M) (hu : Uniform M F Y) (hs : s.Finite) (he : s ⊆ Y)
    (hr : Reject M F s (rest Y s)) : (bad M F Y s).Finite := by
  have a : RealTerm M (fun _ : Env 0 => Y) := Term.param hy
  have b : RealTerm M (fun _ : Env 0 => s) := Term.param (Two.finite_real h hs)
  have hb : bad M F Y s ∈ reals M :=
    (bad_term h hf a b).closed Fin.elim0 (fun i => Fin.elim0 i)
  by_contra hin
  apply hr _ hb (fun _ hj => hj.1) hin
  intro E hE es ei
  obtain ⟨j,jm,jl⟩ := Ramp.minimum ei
  have hbad := es jm
  have hat := (hu.decide (hs.insert j) (insert_subset hbad.1.1 he)).resolve_right hbad.2
  let R := E ∩ {i | j+1 ≤ i}
  have hi : R.Infinite := by
    apply (ei.sdiff (finite_Iic j)).mono
    exact fun _ hj => ⟨hj.1,Nat.lt_of_not_ge hj.2⟩
  have er : R ⊆ rest Y (insert j s) := by
    rintro i ⟨h1,h2⟩
    refine ⟨(es h1).1.1,?_⟩
    rintro k (rfl | hk)
    · exact h2
    · exact (es h1).1.2 k hk
  obtain ⟨n,hn⟩ := hat R (inter_mem_reals h hE (tail_mem_reals h _)) er hi
  refine ⟨max (j+1) n,?_⟩
  have eq : s ∪ E ∩ Iio (max (j+1) n) = insert j s ∪ R ∩ Iio n := by
    ext i
    simp only [R,mem_union,mem_inter_iff,mem_Iio,mem_insert_iff,mem_ofPred_eq]
    by_cases hmem : i ∈ E
    · have := jl i hmem
      simp only [hmem, true_and]
      by_cases hsi : i ∈ s <;> simp [hsi]
      omega
    · have ne : i ≠ j := fun e => hmem (e.symm ▸ jm)
      simp [hmem,ne]
  exact eq.symm ▸ hn

end Galvin

end Idempotent_Ultrafilters.Universe
