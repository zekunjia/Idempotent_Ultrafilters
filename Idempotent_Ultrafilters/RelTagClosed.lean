module

public import Idempotent_Ultrafilters.RelTagCode

/-! # Relative closure of tagged profiles -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

variable {f} {J : Bool → Mixed.Family} {K : Bool → V}

theorem Represents.closed (e : Represents M K f J) (h : TransitiveZF M)
    (cj : ∀ b, Dyadic.Closed M (J b)) (b : Bool) : Closed M K b := by
  intro A ma R mr approx
  choose B mb S ms wit matchAt using approx
  have checks (n : ℕ) := (e b _ (mb n) _ (ms n)).mp (wit n)
  have eq (i : ℕ) : ∀ᶠ n in atTop, i ∈ S n ↔ i ∈ R :=
    (eventually_gt_atTop i).mono fun n hn => (matchAt n i hn).2
  have hd (i : ℕ) : ∀ᶠ n in atTop, i ∈ header (S n) ↔ i ∈ header R :=
    eq (Bases.cell i 0)
  apply (e b A ma R mr).mpr
  refine ⟨(cj b).2.2 _ (header_mem h mr) ?_,?_,?_⟩
  · intro k
    obtain ⟨n,ok⟩ := (eventually_all.mpr fun i : Fin k => hd i.val).exists
    exact ⟨_,(checks n).1,fun i hi => ok ⟨i,hi⟩⟩
  · intro i
    obtain ⟨n,d,g⟩ := ((eventually_gt_atTop (i+1)).and (hd (i+i))).exists
    exact (matchAt n _ d).1.symm.trans (((checks n).2.1 i).trans g)
  · intro i m
    let p := Bases.cell i (m+1)
    obtain ⟨n,l,u,v⟩ := ((eq p).and ((hd (f p + f p + 1)).and (hd (i+i+1)))).exists
    exact l.symm.trans (((checks n).2.2 i m).trans (iff_congr u v))

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
