module

public import Idempotent_Ultrafilters.NumericEndpoints
public import Idempotent_Ultrafilters.UniverseBinary

/-!
# Internal compression of binary supports

Move each occupied position through a numerical map, merging repeats.
The resulting bit test uses an existential quantifier over source
positions. This gives a graph in the model for every internally coded
map, without any monotonicity assumption. For monotone maps, endpoints
commute with compression and separated sums remain sums.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName Words

def squeeze (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else encode (compress k (Words.decode n))

variable {k : ℕ → ℕ} {m n : ℕ}

theorem squeeze_low (hk : Monotone k) (hn : n ≠ 0) :
    Binary.low (squeeze k n) = k (Binary.low n) := by
  rw [squeeze,ite_eq_right hn,low_encode,lo_compress hk,← low_encode,encode_decode hn]

theorem squeeze_high (hk : Monotone k) (hn : n ≠ 0) :
    Binary.high (squeeze k n) = k (Binary.high n) := by
  rw [squeeze,ite_eq_right hn,high_encode,hi_compress hk,← high_encode,encode_decode hn]

theorem squeeze_add (hk : Monotone k) (hm : m ≠ 0) (hn : n ≠ 0)
    (he : k (Binary.high m) < k (Binary.low n)) :
    squeeze k (n + m) = squeeze k n + squeeze k m := by
  have sep : hi (Words.decode m) < lo (Words.decode n) := by
    rw [← high_encode,← low_encode,encode_decode hm,encode_decode hn]
    exact lt_of_not_ge fun h => he.not_ge (hk h)
  have sep' : hi (compress k (Words.decode m)) < lo (compress k (Words.decode n)) := by
    rw [hi_compress hk,lo_compress hk,← high_encode,← low_encode,encode_decode hm,encode_decode hn]
    exact he
  have e : Words.decode (n+m) = glue (Words.decode m) (Words.decode n) := by
    rw [← decode_encode (glue _ _),encode_glue sep,encode_decode hm,encode_decode hn,Nat.add_comm]
  simp only [squeeze,ite_eq_right hm,ite_eq_right hn,ite_eq_right (show n+m ≠ 0 by omega)]
  rw [e,compress_glue,encode_glue sep',Nat.add_comm]

theorem squeeze_bit (k : ℕ → ℕ) (n i : ℕ) :
    (squeeze k n).testBit i = true ↔ ∃ j, n.testBit j = true ∧ k j = i := by
  by_cases hn : n = 0
  · simp [hn,squeeze]
  rw [squeeze,ite_eq_right hn,← Nat.mem_bitIndices,← List.mem_toFinset,
    encode,Finset.toFinset_bitIndices_sum_two_pow]
  change i ∈ (Words.decode n).val.image k ↔ _
  simp only [decode_val hn,Finset.mem_image,List.mem_toFinset,Nat.mem_bitIndices]

private theorem bit_quotient (n i : ℕ) :
    n.testBit i = true ↔ ∃ j : ℕ, j * 2 ^ i ≤ n ∧ n < (j+1) * 2 ^ i ∧ ¬ 2 ∣ j := by
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,
    ← Nat.le_div_iff_mul_le hp,← Nat.div_lt_iff_lt_mul hp]
  constructor
  · intro he
    exact ⟨n / 2 ^ i,le_rfl,Nat.lt_succ_self _,by omega⟩
  · rintro ⟨j,h₁,h₂,h₃⟩
    omega

variable {M : Set V} {d : ℕ} {a b : Env d → ℕ}

theorem bit_def (h : TransitiveZF M) (ha : Number M a) (hb : Number M b) :
    Definable M (fun v => (a v).testBit (b v) = true) := by
  have two : Number M (fun _ : Env (d+1) => 2) := Term.param (nat_mem_model h 2)
  let p := exponentiation h two hb.lift
  let j := (first M d).num h
  have test : Definable M fun v => ∃ q : ℕ,
      q * 2 ^ b v ≤ a v ∧ a v < (q+1) * 2 ^ b v ∧ ¬ 2 ∣ q := by
    apply exNat h
    apply Definable.and
    · exact (ha.lift.mem (times h j p)).neg.congr fun _ _ => by simp
    · exact ((ha.lift.mem (times h (Number.succ j h) p)).congr
        fun _ _ => nat_mem).and (divides_def h two j).neg
  exact test.congr fun _ _ => (bit_quotient _ _).symm

private theorem squeeze_eq_iff (k : ℕ → ℕ) (m n : ℕ) :
    (∀ i, m.testBit i = true ↔ ∃ j, n.testBit j = true ∧ k j = i) ↔ m = squeeze k n := by
  constructor
  · intro he
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr ((he i).trans (squeeze_bit _ _ _).symm)
  · rintro rfl
    exact squeeze_bit _ _

theorem squeeze_number (h : TransitiveZF M) (hk : omegaGraph (fun n => nat (k n)) ∈ M) :
    Unary M (squeeze k) := by
  intro l f hf
  apply Term.of_graph fun _ _ => nat_mem_model h _
  let m := (first M l).num h
  have test : Definable M (fun v : Env (l+1) => ∀ i : ℕ, (num (v 0)).testBit i = true ↔
      ∃ j : ℕ, (f (drop v)).testBit j = true ∧ k j = i) := by
    apply allNat h
    let i := (first M (l+1)).num h
    apply (bit_def h m.lift i).iff
    apply exNat h
    let j := (first M (l+2)).num h
    exact (bit_def h hf.lift.lift.lift j).and
      (((apply_number h hk j).eq i.lift).congr fun _ _ => nat_inj.eq_iff)
  apply (((first M l).mem (Term.param h.infinity)).and test).congr
  intro v _
  rw [squeeze_eq_iff]
  change v 0 ∈ ZFSet.omega ∧ num (v 0) = squeeze k (f (drop v)) ↔
    v 0 = nat (squeeze k (f (drop v)))
  constructor
  · rintro ⟨hm,he⟩
    exact (nat_num hm).symm.trans (congrArg nat he)
  · intro e
    rw [e,num_nat]
    exact ⟨nat_mem_omega _,rfl⟩

theorem squeeze_mem (h : TransitiveZF M) (hk : omegaGraph (fun n => nat (k n)) ∈ M) :
    omegaGraph (fun n => nat (squeeze k n)) ∈ M :=
  Unary.graph_mem (squeeze_number h hk) h

end Idempotent_Ultrafilters.Universe
