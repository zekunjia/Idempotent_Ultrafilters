module

public import Idempotent_Ultrafilters.RelTagInternal
public import Idempotent_Ultrafilters.RelTagClosed

/-! # Finite agreement witnesses for compact bodies of coded samples -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

variable {f} {J : Bool → Mixed.Family} {K : Bool → V}

theorem Represents.trace (e : Represents M K f J) (h : TransitiveZF M)
    (mf : MapCode M f) (cj : ∀ b, Dyadic.Closed M (J b)) {b : Bool}
    (hs : s ∈ Dyadic.samples (Dyadic.weave numbers) (J b)) :
    Traced M K (tagged f) s := by
  have approx (k : ℕ) : ∃ z, raw z ∈ J b ∧ ∀ i < k, i ∈ raw z ↔ i ∈ raw s := by
    obtain ⟨A,ma,ea⟩ := mem_iInter.mp hs k
    obtain ⟨z,rfl⟩ := raw_onto A
    exact ⟨z,ma,fun i hi => ea ⟨i,hi⟩⟩
  choose z mz u using approx
  have eq (i : ℕ) : ∀ᶠ k in atTop, i ∈ raw (z k) ↔ i ∈ raw s :=
    (eventually_gt_atTop i).mono fun k hk => u k i hk
  have ar (n : ℕ) : ∀ᶠ k in atTop,
      n ∈ agreement (tagged f) (z k) ↔ n ∈ agreement (tagged f) s := by
    by_cases r : ∃ i j, n = Bases.cell i j
    · obtain ⟨i,j,rfl⟩ := r
      cases j with
      | zero =>
        change ∀ᶠ k : ℕ in atTop, i ∈ header (agreement (tagged f) (z k)) ↔
          i ∈ header (agreement (tagged f) s)
        simp only [read_header]
        exact eq i
      | succ j =>
        simp only [agreement_cell,tagged,Nat.succ_ne_zero,ite_false,tail_bit]
        let p := f (Bases.cell i (j+1))
        exact ((eq (p+p+1)).and (eq (i+i+1))).mono fun _ d => iff_congr d.1 d.2
    · have nr (t : Sample) : n ∉ agreement (tagged f) t :=
        fun ⟨i,m,u,_⟩ => r ⟨i,m,u⟩
      exact Eventually.of_forall fun _ => iff_of_false (nr _) (nr _)
  refine ⟨b,fun a k => ?_⟩
  have pad (n : ℕ) : ∀ᶠ l in atTop, n ∈ padded a (z l) ↔ n ∈ padded a s := by
    cases n with
    | zero => simp [pad_zero]
    | succ n => simp only [pad_succ]; exact eq (n+n)
  obtain ⟨l,d⟩ := (eventually_all.mpr fun i : Fin k =>
    (pad i.val).and (ar i.val)).exists
  have mx := (cj b).2.1 (mz l)
  have ma := padded_mem h mx a
  have mr := array_mem h mf mx
  exact ⟨_,ma,_,mr,(e b _ ma _ mr).mpr (check_values f (mz l) a),fun i hi => d ⟨i,hi⟩⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
