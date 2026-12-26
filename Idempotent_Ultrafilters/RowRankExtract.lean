module

public import Idempotent_Ultrafilters.RowRank
public import Idempotent_Ultrafilters.Extract

/-! # Row extraction on an arbitrary prescribed least-rank tree -/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Set Filter

variable {p v : UF} {B : Mask}

/-- Dense openness on the subsets of B, expressed on the basis of
neighborhoods fixing coordinates on a small subset of B. -/
structure DenseOpenOn (v : UF) (B : Mask) (U : Set Mask) : Prop where
  inside : ∀ x ∈ U, x ⊆ B
  dense : ∀ x ⊆ B, ∀ E ⊆ B, Eᶜ ∈ v → ∃ y ∈ U, x ∩ E = y ∩ E
  neighborhood : ∀ x ∈ U, ∃ E ⊆ B, Eᶜ ∈ v ∧ ∀ y ⊆ B, x ∩ E = y ∩ E → y ∈ U

theorem Regular.denseOpenOn {f : Test} (d : Regular v f) (hb : B ∈ v) :
    DenseOpenOn v B {x | x ⊆ B ∧ Local v f x} := by
  refine ⟨fun _ e => e.1, ?_, ?_⟩
  · intro x xb E _ hE
    obtain ⟨y,r,l⟩ := d _ (inter_mem hb hE) x
    refine ⟨y,⟨?_,l⟩,?_⟩
    · intro i hi
      by_contra k
      exact k (xb ((r i (fun a => k a.1)).mpr hi))
    · ext i
      exact and_congr_left fun ie => r i (fun a => a.2 ie)
  · rintro x ⟨xb,l⟩
    obtain ⟨D,hD,g⟩ := l.transport
    refine ⟨B \ D,sdiff_subset,mem_of_superset hD (fun _ i e => e.2 i),fun y yb eq =>
      ⟨yb,(g y ?_).1⟩⟩
    intro i hi
    have e := Set.ext_iff.mp eq i
    exact ⟨fun ix => (e.mp ⟨ix,xb ix,hi⟩).1,fun iy => (e.mpr ⟨iy,yb iy,hi⟩).1⟩

/-- The rows are the children of the given tree, not those of a replacement
representation of the same ultrafilter. -/
theorem Tree.Least.rows {t : ℕ → Tree ℕ} (d : (Tree.node t).Least p v)
    (hp : IsSelective p) :
    ∃ B ∈ v, ∃ W ⊆ Bᶜ, ∃ P ∈ p, ∃ (r : ℕ → UF) (E E' : ℕ → Mask),
      (∀ A : Mask, A ∈ v ↔ {i ∈ P | A ∈ r i} ∈ p) ∧
      (∀ i ∈ P, E i ⊆ B ∧ E' i ⊆ E i ∧ E i ∈ r i ∧ E' i ∈ r i ∧ (E i)ᶜ ∈ v) ∧
      P.Pairwise (fun i j => Disjoint (E' i) (E' j)) ∧
      ∀ i ∈ P, ∃ U, DenseOpenOn v B U ∧
        ∀ x ∈ U, (t i).eval p (bits (W ∪ x)) ↔ x ∈ r i := by
  let f := fun i (x : Mask) => (t i).eval p (bits x)
  have hm (i) : Monotone (f i) := by
    intro x y h
    apply (show (t i).Mono from d.mono i).eval
    intro j
    rw [Bool.le_iff_imp,bits_true,bits_true]
    exact fun a => h a
  have he : Converges p v f := by
    intro x
    simpa only [show supp (bits x) = x from support_bits x,Tree.eval,f] using
      (d.computes (bits x)).symm
  obtain ⟨B,hb,w,u,hl,hu⟩ := extract hp he hm d.no_restriction
  obtain ⟨D,H,hH,hd,hs⟩ := hl.disjoint hp (mem_of_superset hu (fun _ a => a.1))
  have sep (i) : ∃ C : Mask, Cᶜ ∈ v ∧ (u i ≠ v → C ∈ u i) := by
    by_cases a : u i = v
    · exact ⟨∅,by rw [compl_empty]; exact univ_mem,fun g => (g a).elim⟩
    obtain ⟨C,k,g⟩ := separate a
    exact ⟨C,g,fun _ => k⟩
  choose C hc using sep
  let P := H ∩ {i | B ∈ u i} ∩ {i | u i ≠ v ∧ ∀ x, Local v (fun y => f i (fill B w y)) x →
        (f i (fill B w x) ↔ x ∈ u i)}
  have hP : P ∈ p := inter_mem (inter_mem hH ((hl B).mp hb)) hu
  let E := fun i => B ∩ C i
  refine ⟨B,hb,w \ B,fun _ a => a.2,P,hP,u,E,fun i => E i ∩ D i,?_,?_,?_,?_⟩
  · intro A
    exact (hl A).trans ⟨inter_mem hP,fun q => mem_of_superset q (fun _ z => z.2)⟩
  · intro i hi
    have e : E i ∈ u i := inter_mem hi.1.2 ((hc i).2 hi.2.1)
    exact ⟨inter_subset_left,inter_subset_left,e,inter_mem e (hd i hi.1.1),
      mem_of_superset (hc i).1 (fun _ j k => j k.2)⟩
  · intro i hi j hj ij
    exact (hs hi.1.1 hj.1.1 ij).mono inter_subset_right inter_subset_right
  · intro i hi
    have localize := regular_fill (hm i) (d.no_restriction i) hb w
    refine ⟨_,localize.denseOpenOn hb,fun x hx => ?_⟩
    have e : fill B w x = (w \ B) ∪ x := by rw [fill,inter_eq_self_of_subset_left hx.1]
    rw [← e]
    exact hi.2.2 x hx.2

end Idempotent_Ultrafilters.Selective
