module

public import Idempotent_Ultrafilters.RawAlignment
public import Idempotent_Ultrafilters.UniverseEncoding
public import Idempotent_Ultrafilters.UniverseBinary
public import Idempotent_Ultrafilters.UniverseDiagonal

/-! # Simultaneous tail cutoffs for two arrays of reals -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile

open ForcingName

variable {M : Set V}

def Covers (R S Y : Set ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ i m : ℕ, m ∈ Y → k i ≤ m → Bases.cell i m ∈ R ∧ Bases.cell i m ∈ S

private theorem tail_def (h : TransitiveZF M) {l : ℕ} {r s y : Env l → Set ℕ}
    {i n : Env l → ℕ} (hr : RealTerm M r) (hs : RealTerm M s) (hy : RealTerm M y)
    (hi : Number M i) (hn : Number M n) :
    Definable M fun v => ∀ m ∈ y v, n v ≤ m →
      Bases.cell (i v) m ∈ r v ∧ Bases.cell (i v) m ∈ s v := by
  apply allNat h
  have m := (first M l).num h
  have c := numbered h hi.lift m
  exact (FilterTest.digit m hy.weaken).imp ((Diagonal.le hn.lift m).imp
    ((FilterTest.digit c hr.weaken).and (FilterTest.digit c hs.weaken)))

theorem covers_def (h : TransitiveZF M) {l : ℕ} {r s y : Env l → Set ℕ}
    {k : Env l → ℕ → ℕ} (hr : RealTerm M r) (hs : RealTerm M s) (hy : RealTerm M y)
    (hk : Number M (fun v : Env (l+1) => k (drop v) (num (v 0)))) :
    Definable M (fun v => Covers (r v) (s v) (y v) (k v)) := by
  unfold Covers
  apply allNat h
  exact tail_def h hr.weaken hs.weaken hy.weaken ((first M l).num h) hk

theorem cutoff_exists (h : TransitiveZF M) {R S Y : Set ℕ}
    (hr : R ∈ reals M) (hs : S ∈ reals M) (hy : Y ∈ reals M)
    (e : ∀ i : ℕ, ∃ n : ℕ, ∀ m ∈ Y, n ≤ m → Bases.cell i m ∈ R ∧ Bases.cell i m ∈ S) :
    ∃ k, MapCode M k ∧ Covers R S Y k := by
  let P (i n : ℕ) := ∀ m ∈ Y, n ≤ m → Bases.cell i m ∈ R ∧ Bases.cell i m ∈ S
  have test : Diagonal.BinaryTest M P := by
    intro l i n hi hn
    exact tail_def h (r := fun _ => R) (s := fun _ => S) (y := fun _ => Y)
      (Term.param hr) (Term.param hs) (Term.param hy) hi hn
  have u : Unary M (Diagonal.pick (P := P) e) := fun hi => Diagonal.least h test e hi
  exact ⟨_,Unary.graph_mem u h,Diagonal.pick_spec (P := P) e⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile
