module

public import Idempotent_Ultrafilters.UniverseEndpoints
public import Idempotent_Ultrafilters.Binary

/-!
# Binary endpoints as internal numerical functions

Iteration gives exponentiation, so both the divisibility and the size
tests for powers of two are first order. The endpoints are uniquely
determined by their numerical lower cuts; the zero input is treated
separately in both tests.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName
open Idempotent_Ultrafilters.Binary

variable {M : Set V} {k : ℕ} {a b : Env k → ℕ}

theorem exponentiation (h : TransitiveZF M) : Binary M (fun i j => i ^ j) :=
  iteration (s := fun _ => 1) (t := fun i j => j*i) h
    (fun _ => Term.param (nat_mem_model h 1)) (fun hi hj => times h hj hi)
    (fun i j => i ^ j) (fun _ => pow_zero _) (fun _ _ => pow_succ _ _)

theorem divides_def (h : TransitiveZF M) (ha : Number M a) (hb : Number M b) :
    Definable M (fun v => a v ∣ b v) := by
  change Definable M (fun v => ∃ j : ℕ, b v = a v * j)
  apply exNat h
  exact (hb.lift.eq (times h ha.lift ((first M k).num h))).congr fun _ _ => nat_inj.eq_iff

theorem Unary.graph_mem {f : ℕ → ℕ} (hf : Unary M f) (h : TransitiveZF M) :
    omegaGraph (fun i => nat (f i)) ∈ M := by
  obtain ⟨g,hg,he⟩ := (hf ((first M 0).num h)).graph_mem h h.infinity
  convert hg using 1
  ext z
  rw [mem_omegaGraph,he]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨nat i,nat_mem_omega _,by simp⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨i,rfl⟩ := mem_omega.mp hx
    exact ⟨i,by simpa only [num_nat] using e⟩

theorem unary_of_cut (h : TransitiveZF M) {f : ℕ → ℕ}
    (hc : ∀ {l : ℕ} {i n : Env l → ℕ}, Number M i → Number M n →
      Definable M (fun v => i v ≤ f (n v))) : Unary M f := by
  intro d n hn
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  let i := (first M d).num h
  have hd := (hc i hn.lift).and (hc (Number.succ i h) hn.lift).neg
  apply (((first M d).mem (Term.param h.infinity)).and hd).congr
  intro v _
  change v 0 ∈ ZFSet.omega ∧ num (v 0) ≤ f (n (drop v)) ∧
    ¬ num (v 0) + 1 ≤ f (n (drop v)) ↔ v 0 = nat (f (n (drop v)))
  constructor
  · rintro ⟨hv,h₁,h₂⟩
    have he : num (v 0) = f (n (drop v)) := by omega
    exact (nat_num hv).symm.trans (congrArg nat he)
  · intro e
    rw [e,num_nat]
    exact ⟨nat_mem_omega _,le_rfl,Nat.not_succ_le_self _⟩

private theorem zero_def (h : TransitiveZF M) (ha : Number M a) :
    Definable M (fun v => a v = 0) :=
  (ha.eq (Term.param (nat_mem_model h 0))).congr fun _ _ => nat_inj.eq_iff

private theorem endpoint_cut (h : TransitiveZF M) {f : ℕ → ℕ} (hz : f 0 = 0)
    {R : ℕ → ℕ → Prop} (hr : ∀ {l : ℕ} {u v : Env l → ℕ}, Number M u → Number M v →
      Definable M (fun w => R (u w) (v w)))
    (ht : ∀ {n i : ℕ}, n ≠ 0 → (R (2 ^ i) n ↔ i ≤ f n)) : Unary M f := by
  apply unary_of_cut h
  intro l i n hi hn
  have two : Number M (fun _ : Env l => 2) := Term.param (nat_mem_model h 2)
  apply ((zero_def h hi).or ((zero_def h hn).neg.and (hr (exponentiation h two hi) hn))).congr
  intro v _
  by_cases he : n v = 0
  · simp [he,hz]
  · rw [ht he]
    exact ⟨fun e => e.elim (fun eq => eq.symm ▸ Nat.zero_le _) And.right,
      fun e => Or.inr ⟨he,e⟩⟩

theorem low_number (h : TransitiveZF M) : Unary M low :=
  endpoint_cut h (by simp [low]) (R := (· ∣ ·)) (divides_def h) fun hn => pow_dvd_iff hn

theorem high_number (h : TransitiveZF M) : Unary M high :=
  endpoint_cut h (Nat.log_zero_right 2) (R := (· ≤ ·))
    (fun hu hv => (hv.mem hu).neg.congr fun _ _ => by simp)
    fun hn => (Nat.le_log_iff_pow_le Nat.one_lt_two hn).symm

theorem low_mem (h : TransitiveZF M) : omegaGraph (fun i => nat (low i)) ∈ M :=
  Unary.graph_mem (low_number h) h

theorem high_mem (h : TransitiveZF M) : omegaGraph (fun i => nat (high i)) ∈ M :=
  Unary.graph_mem (high_number h) h

end Idempotent_Ultrafilters.Universe
