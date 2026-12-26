module

public import Idempotent_Ultrafilters.Readout
public import Idempotent_Ultrafilters.Rows

/-! # Synchronized finite approximations for two inputs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter List Set
open scoped Classical

def coord (z : Input) (j : Bool) : Bits := if j then z.2 else z.1

/-- A countable test family, with a common set along which the answers stabilize. -/
structure Test where
  H : Queries
  reads : ∀ i, Reads (H i)
  c : Block → Bits
  X : Set ℕ
  stable : ∀ t i, ∀ᶠ n in atTop, n ∈ X → (n ∈ H i (sample t) ↔ c t i = true)

theorem common_test {U : Ultrafilter ℕ} (h : PPoint U) {H : Queries}
    (hH : ∀ i, Reads (H i)) :
    ∃ T : Test, T.H = H ∧ T.X ∈ U := by
  let c := fun t => answers U H (sample t)
  let A (v : Block × ℕ) := {n | n ∈ H v.2 (sample v.1) ↔ c v.1 v.2 = true}
  have ha (v : Block × ℕ) : A v ∈ U := by
    by_cases hv : H v.2 (sample v.1) ∈ U
    · simp [A, c, answers, hv]
    · simp only [A,c,answers,decide_eq_true_eq,hv,iff_false]
      exact Ultrafilter.compl_mem_iff_notMem.mpr hv
  obtain ⟨e,he⟩ := exists_surjective_nat (Block × ℕ)
  obtain ⟨X,hX,hx⟩ := h.2 (A ∘ e) (fun i => ha (e i))
  refine ⟨⟨H,hH,c,X,?_⟩,rfl,hX⟩
  intro t i
  obtain ⟨k,hk⟩ := he (t,i)
  have h' := hx k
  rw [Function.comp_apply, hk] at h'
  exact eventually_atTop.mpr h'

structure Frame where
  n : ℕ
  a : Bool → Block
  s : Bool → List Bool
  t : Bool → Block
  deriving Inhabited

instance : Countable Frame :=
  Function.Injective.countable
    (f := fun p : Frame => (p.n,p.a,p.s,p.t)) (by rintro ⟨⟩ ⟨⟩ h; simp_all)

def Ready (T : Test) (p : Frame) : Prop := ∀ j,
  DensePair T.c (p.a j) (p.s j) ∧ p.a j <+: p.t j ∧
    ∀ i, ∀ h : i < (p.s j).length, ∀ n, p.n ≤ n → n ∈ T.X →
      (n ∈ T.H i (sample (p.t j)) ↔ (p.s j)[i]'h = true)

def Aligned (p : Frame) (z : Input) : Prop := ∀ j, Fits (p.a j) (coord z j)

def Next (T : Test) (p : Frame) (cut : ℕ) (q : Frame) : Prop :=
  Ready T q ∧ cut < q.n ∧ ∀ j,
    p.a j <+: q.a j ∧ p.s j <+: q.s j ∧ (p.s j).length < (q.s j).length ∧
    (p.a j).length < (q.a j).length ∧
    ∀ A : Set ℕ, (∀ i, i < (q.a j).length → (i ∈ A ↔ i ∈ sample (q.a j))) →
      ∀ i, i < (p.s j).length → ∀ n, n < cut →
        (n ∈ T.H i A ↔ n ∈ T.H i (sample (p.t j)))

end Idempotent_Ultrafilters.Rows
