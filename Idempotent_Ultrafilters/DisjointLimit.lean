module

public import Idempotent_Ultrafilters.Generated
public import Idempotent_Ultrafilters.UniversalTest

/-! # A diagonal obstruction to iterated disjoint decompositions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter
open scoped Classical

def Splits (p : UF) (K : Set UF) (r : UF) : Prop :=
  ∃ (f : ℕ → UF) (D : ℕ → Set ℕ) (H : Set ℕ), H ∈ p ∧ Limits p r f ∧
    (∀ i ∈ H, f i ∈ K ∧ D i ∈ f i) ∧ H.Pairwise (fun i j => Disjoint (D i) (D j))

variable {p r : UF} {K : Set UF}

private theorem patch {f : ℕ → UF} {D : ℕ → Set ℕ} {H : Set ℕ}
    (hd : ∀ i ∈ H, D i ∈ f i) (hp : H.Pairwise (fun i j => Disjoint (D i) (D j)))
    (F : ℕ → Bits → Bits) (hc : ∀ i, Continuous (F i)) :
    ∃ G : Bits → Bits, Continuous G ∧ ∀ i ∈ H, ∀ x, supp (G x) ∈ f i ↔ supp (F i x) ∈ f i := by
  have owner (j : ℕ) : ∃ i, ∀ k ∈ H, j ∈ D k → i = k := by
    by_cases h : ∃ i ∈ H, j ∈ D i
    · obtain ⟨i,hi,hj⟩ := h
      exact ⟨i,fun k hk he => by_contra fun hn => disjoint_left.mp (hp hi hk hn) hj he⟩
    · exact ⟨0,fun k hk he => (h ⟨k,hk,he⟩).elim⟩
  choose a ha using owner
  refine ⟨fun x j => F (a j) x j,continuous_pi (fun j => continuous_pi_iff.mp (hc _) j),?_⟩
  intro i hi x
  have e : ∀ j ∈ D i, F (a j) x j = F i x j := fun j hj => by rw [ha j i hi hj]
  exact ⟨fun h => mem_of_superset (inter_mem (hd i hi) h)
      fun j hj => (e j hj.1).symm.trans hj.2,
    fun h => mem_of_superset (inter_mem (hd i hi) h) fun j hj => (e j hj.1).trans hj.2⟩

/-- A repeatable disjoint decomposition simulates every well-founded limit tree. -/
theorem simulate (h : ∀ u ∈ K, Splits p K u) (t : Tree ℕ) (hu : r ∈ K) :
    ∃ F : Bits → Bits, Continuous F ∧ ∀ x, t.eval p x ↔ supp (F x) ∈ r := by
  induction t generalizing r with
  | leaf f hf =>
    refine ⟨fun x _ => f x,continuous_pi (fun _ => hf),fun x => ?_⟩
    exact ⟨fun he => univ_mem' (fun _ => he),fun he =>
      (Ultrafilter.nonempty_of_mem he).elim fun _ hx => hx⟩
  | node t ih =>
    obtain ⟨f,D,H,hH,hr,hd,hp⟩ := h r hu
    have aux (i : ℕ) : ∃ G : Bits → Bits, Continuous G ∧
        (i ∈ H → ∀ x, (t i).eval p x ↔ supp (G x) ∈ f i) := by
      by_cases hi : i ∈ H
      · obtain ⟨G,hg,he⟩ := ih i (hd i hi).1
        exact ⟨G,hg,fun _ => he⟩
      · exact ⟨id,continuous_id,fun he => (hi he).elim⟩
    choose F hc he using aux
    obtain ⟨G,hg,hG⟩ := patch (f := f) (fun i hi => (hd i hi).2) hp F hc
    refine ⟨G,hg,fun x => ?_⟩
    rw [Tree.eval,hr]
    exact ⟨fun ht => mem_of_superset (inter_mem hH ht) fun i hi =>
        (hG i hi.1 x).mpr ((he i hi.1 x).mp hi.2),
      fun ht => mem_of_superset (inter_mem hH ht) fun i hi =>
        (he i hi.1 x).mpr ((hG i hi.1 x).mp hi.2)⟩

theorem no_simulation (hf : Free p) (h : ∀ u ∈ K, Splits p K u) (hu : r ∈ K)
    (t : Tree ℕ) (ht : ∀ x, t.eval p x ↔ supp x ∈ r) : False := by
  obtain ⟨s,hs⟩ := t.antidiagonal hf
  obtain ⟨F,hF,he⟩ := simulate h s hu
  obtain ⟨x,hx⟩ := universal_diagonal F hF
  have hh := he x
  rw [hs,ht,hx] at hh
  exact iff_not_self hh.symm

theorem generated_of_split (hf : Free p)
    (hs : ∀ u, Represented p u → Free u → Splits p {v | Represented p v ∨ Generated p v} u)
    (hr : Represented p r) : Generated p r := by
  let K := {u | Represented p u ∧ ¬ Generated p u}
  have h (u) (hu : u ∈ K) : Splits p K u := by
    have hfree : Free u := by
      by_contra hn
      obtain ⟨n,rfl⟩ := point_of_not_free hn
      exact hu.2 (.point n)
    obtain ⟨f,D,H,hH,he,hd,hp⟩ := hs u hu.1 hfree
    have hg : {i | ¬ Generated p (f i)} ∈ p :=
      Ultrafilter.compl_mem_iff_notMem.mpr (fun h' => hu.2 (Generated.of_large he h'))
    refine ⟨f,D,_,inter_mem hH hg,he,?_,hp.mono inter_subset_left⟩
    intro i hi
    exact ⟨⟨(hd i hi.1).1.resolve_right hi.2,hi.2⟩,(hd i hi.1).2⟩
  by_contra hn
  obtain ⟨t,hmono,he⟩ := hr
  exact no_simulation hf h (r := r) ⟨⟨t,hmono,he⟩,hn⟩ t he

end Idempotent_Ultrafilters.Selective
