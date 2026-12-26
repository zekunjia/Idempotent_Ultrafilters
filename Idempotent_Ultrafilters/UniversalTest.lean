module

public import Idempotent_Ultrafilters.Selective
public import Idempotent_Ultrafilters.Table

/-!
# A universal evaluator of Baire class one

An input marks cylinders separately for each output coordinate. Take their
union, evaluating these open sets on the input itself.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Selective

open Primary.Term Filter
open scoped Classical

def mark (x : Bits) (k n : ℕ) := x (Nat.pair k (Nat.pair n (pattern x n)))

noncomputable def universal (x : Bits) : Bits :=
  fun k => decide (∃ n, mark x k n = true)

def stage : ℕ → Bits → Bits
  | 0, _ => fun _ => false
  | n+1, x => fun k => stage n x k || mark x k n

theorem continuous_pattern (n : ℕ) : Continuous (fun x : Bits => pattern x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (continuous_of_discreteTopology
      (f := fun p : ℕ × Bool => Nat.pair p.1 (digit p.2))).comp (ih.prodMk (continuous_apply n))

theorem continuous_mark (k n : ℕ) : Continuous (fun x : Bits => mark x k n) := by
  have h := (continuous_of_discreteTopology (f := fun r => Nat.pair k (Nat.pair n r))).comp
    (continuous_pattern n)
  exact continuous_index (f := fun (x : Bits) i => x i) h (fun i => continuous_apply i)

theorem continuous_stage (n : ℕ) : Continuous (stage n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine continuous_pi fun k => ?_
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 || p.2)).comp
      ((continuous_pi_iff.mp ih k).prodMk (continuous_mark k n))

theorem stage_true (n : ℕ) (x : Bits) (k : ℕ) :
    stage n x k = true ↔ ∃ i < n, mark x k i = true := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    simp only [stage,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,hi,he⟩|h)
      · exact ⟨i,Nat.lt_succ_of_lt hi,he⟩
      · exact ⟨n,Nat.lt_succ_self _,h⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
      · exact Or.inr he
      · exact Or.inl ⟨i,hlt,he⟩

theorem stage_eventually {p : Ultrafilter ℕ} (hf : Free p) (x : Bits) (k : ℕ) :
    ∀ᶠ n in p, stage n x k = universal x k := by
  by_cases h : ∃ n, mark x k n = true
  · obtain ⟨i,hi⟩ := h
    apply mem_of_superset (hf.tail (i+1))
    intro n hn
    exact ((stage_true n x k).mpr ⟨i,hn,hi⟩).trans (decide_eq_true ⟨i,hi⟩).symm
  · refine Eventually.of_forall fun n => Bool.eq_iff_iff.mpr ?_
    rw [stage_true,universal,decide_eq_true_eq]
    exact ⟨fun ⟨i,_,hi⟩ => ⟨i,hi⟩, fun e => (h e).elim⟩

theorem universal_diagonal (F : Bits → Bits) (hf : Continuous F) :
    ∃ x, universal x = F x := by
  choose L hL using fun k => continuous_bit_bound (continuous_pi_iff.mp hf k)
  let x : Bits := fun j =>
    let k := j.unpair.1
    let n := j.unpair.2.unpair.1
    let t := j.unpair.2.unpair.2
    decide (n = L k ∧ ∃ y, pattern y n = t ∧ F y k = true)
  refine ⟨x, funext fun k => Bool.eq_iff_iff.mpr ?_⟩
  have hx (n : ℕ) : mark x k n = true ↔
      n = L k ∧ ∃ y, pattern y n = pattern x n ∧ F y k = true := by
    simp only [mark,x,Nat.unpair_pair,decide_eq_true_eq]
  simp only [universal,decide_eq_true_eq,hx]
  constructor
  · rintro ⟨n,rfl,y,he,hy⟩
    exact (hL k x y (agree_of_pattern he.symm)).trans hy
  · exact fun e => ⟨L k,rfl,x,rfl,e⟩

theorem continuous_eventually {p : Ultrafilter ℕ} (hf : Free p) (x : Bits)
    (f : Bits → Bool) (hc : Continuous f) :
    ∀ᶠ n in p, f (stage n x) = f (universal x) := by
  obtain ⟨k,hk⟩ := continuous_bit_bound hc
  have h : (⋂ i ∈ Set.Iio k, {n | stage n x i = universal x i}) ∈ p :=
    (biInter_mem (Set.finite_Iio k)).mpr (fun i _ => stage_eventually hf x i)
  exact mem_of_superset h (fun n hn => hk _ _ (Set.mem_iInter₂.mp hn))

theorem Tree.antidiagonal {p : Ultrafilter ℕ} (hf : Free p) (t : Tree ℕ) :
    ∃ s : Tree ℕ, ∀ x, s.eval p x ↔ ¬ t.eval p (universal x) := by
  induction t with
  | leaf f hc =>
    let g (n : ℕ) := fun x => !(f (stage n x))
    have hg (n : ℕ) : Continuous (g n) :=
      (continuous_of_discreteTopology (f := Bool.not)).comp (hc.comp (continuous_stage n))
    refine ⟨.node (fun n => .leaf (g n) (hg n)), fun x => ?_⟩
    change {n | !(f (stage n x)) = true} ∈ p ↔ ¬ f (universal x) = true
    have he := continuous_eventually hf x f hc
    constructor
    · intro ha ht
      obtain ⟨n,hn,h⟩ := Ultrafilter.nonempty_of_mem (inter_mem ha he)
      change (!(f (stage n x))) = true at hn
      change f (stage n x) = f (universal x) at h
      simp [h,ht] at hn
    · intro ht
      apply mem_of_superset he
      intro n hn
      change f (stage n x) = f (universal x) at hn
      change (!(f (stage n x))) = true
      simp [hn,ht]
  | node t ih =>
    choose s hs using ih
    refine ⟨.node s,fun x => ?_⟩
    rw [eval,eval,← Ultrafilter.compl_mem_iff_notMem]
    have e : {n | (s n).eval p x} = {n | (t n).eval p (universal x)}ᶜ :=
      Set.ext fun n => hs n x
    rw [e]

end Idempotent_Ultrafilters.Selective
