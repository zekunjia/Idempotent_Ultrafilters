module

public import Idempotent_Ultrafilters.UniverseGraphs
public import Idempotent_Ultrafilters.UniverseNumbers

/-! # Internal iteration of a definable map

Finite records are built by pairing and insertion. An existential test
for such a record defines the unique value at a given natural number;
replacement then supplies the entire sequence as a set in the model.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {a : V} {F : V → V} {k : ℕ}

/-- A map whose application to any definable term gives a definable term. -/
def Endomap (M : Set V) (F : V → V) : Prop :=
  ∀ {k : ℕ} {t : Env k → V}, Term M t → Term M (fun v => F (t v))

theorem Endomap.closed (h : Endomap M F) (ha : a ∈ M) : F a ∈ M :=
  (h (Term.param (n := 0) ha)).closed Fin.elim0 (fun i => Fin.elim0 i)

noncomputable def omegaGraph (s : ℕ → V) : V :=
  ZFSet.range (fun i => ZFSet.pair (nat i) (s i))

theorem mem_omegaGraph {s : ℕ → V} {z : V} :
    z ∈ omegaGraph s ↔ ∃ i, ZFSet.pair (nat i) (s i) = z :=
  ZFSet.mem_range

@[simp] theorem pair_mem_omegaGraph {s : ℕ → V} {i : ℕ} {y : V} :
    ZFSet.pair (nat i) y ∈ omegaGraph s ↔ s i = y := by
  simp [mem_omegaGraph,nat_inj.eq_iff]

def OrbitTrace (M : Set V) (F : V → V) (a : V) (b : ℕ) (c t : V) :=
  ZFSet.pair (nat 0) a ∈ t ∧
    ∀ i : ℕ, ∀ x ∈ M, ZFSet.pair (nat i) x ∈ t →
      (i = b → x = c) ∧ (i < b → ZFSet.pair (nat (i+1)) (F x) ∈ t)

theorem finite_orbit (h : TransitiveZF M) {s : ℕ → V} (hs : ∀ i, s i ∈ M) (n : ℕ) :
    ∃ t ∈ M, ∀ i x, ZFSet.pair (nat i) x ∈ t ↔ i < n ∧ x = s i := by
  induction n with
  | zero => exact ⟨∅,h.empty,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨_,insert_mem h (ordered_mem h (nat_mem_model h n) (hs n)) ht,fun i x => ?_⟩
    rw [ZFSet.mem_insert_iff,ZFSet.pair_inj,nat_inj.eq_iff,he,Nat.lt_succ_iff,le_iff_lt_or_eq]
    grind

theorem orbitTrace_iff (h : TransitiveZF M) {s : ℕ → V} (hs : ∀ i, s i ∈ M)
    (h0 : s 0 = a) (hn : ∀ i, s (i+1) = F (s i)) (b : ℕ) (c : V) :
    (∃ t ∈ M, OrbitTrace M F a b c t) ↔ c = s b := by
  constructor
  · rintro ⟨t,_,hz,ht⟩
    have hrec (i : ℕ) (hi : i ≤ b) : ZFSet.pair (nat i) (s i) ∈ t := by
      induction i with
      | zero => rwa [h0]
      | succ i ih =>
        rw [hn]
        exact (ht _ _ (hs i) (ih (Nat.le_of_succ_le hi))).2 hi
    exact ((ht _ _ (hs b) (hrec b le_rfl)).1 rfl).symm
  · rintro rfl
    obtain ⟨t,ht,he⟩ := finite_orbit h hs (b+1)
    refine ⟨t,ht,(he _ _).mpr ⟨Nat.zero_lt_succ _,h0.symm⟩,fun i x _ hx => ?_⟩
    obtain ⟨_,rfl⟩ := (he i x).mp hx
    exact ⟨fun hi => congrArg s hi,
      fun hi => (he _ _).mpr ⟨Nat.succ_lt_succ hi,(hn i).symm⟩⟩

theorem orbitTrace_definable (h : TransitiveZF M) (hf : Endomap M F)
    (ha : a ∈ M) {b : Env k → ℕ} {c t : Env k → V}
    (hb : Number M b) (hc : Term M c) (ht : Term M t) :
    Definable M (fun v => OrbitTrace M F a (b v) (c v) (t v)) := by
  unfold OrbitTrace
  apply ((Term.param (nat_mem_model h 0)).pair (Term.param ha) h |>.mem ht).and
  apply allNat h
  let i (v : Env (k+2)) := num (drop v 0)
  have hi : Number M i := ((first M k).num h).lift
  have hx := first M (k+1)
  have eq : Definable M (fun v : Env (k+2) => i v = b (drop (drop v))) :=
    (hi.eq hb.lift.lift).congr fun _ _ => nat_inj.eq_iff
  have lt : Definable M (fun v : Env (k+2) => i v < b (drop (drop v))) :=
    (hi.mem hb.lift.lift).congr fun _ _ => nat_mem
  have start := (hi.pair hx h).mem ht.weaken.weaken
  have finish := eq.imp (hx.eq hc.weaken.weaken)
  have step := lt.imp (((Number.succ hi h).pair (hf hx) h).mem ht.weaken.weaken)
  apply (start.imp (finish.and step)).all.congr
  intro v _
  simp only [i,drop_cons,Fin.cons_zero]

theorem orbit_term (h : TransitiveZF M) (hf : Endomap M F) (ha : a ∈ M)
    {s : ℕ → V} (hs : ∀ i, s i ∈ M) (h0 : s 0 = a) (hn : ∀ i, s (i+1) = F (s i))
    {b : Env k → ℕ} (hb : Number M b) : Term M (fun v => s (b v)) := by
  apply Term.of_graph fun _ _ => hs _
  have tr := orbitTrace_definable h hf ha hb.lift.lift (first M k).weaken (first M (k+1))
  apply tr.ex.congr
  intro v _
  simp only [drop_cons,Fin.cons_zero]
  exact orbitTrace_iff h hs h0 hn _ _

/-- A given external recursion satisfying the specified equations has a
graph in the model, even though the model need not contain every sequence. -/
theorem orbit_mem (h : TransitiveZF M) (hf : Endomap M F) (ha : a ∈ M)
    {s : ℕ → V} (h0 : s 0 = a) (hn : ∀ i, s (i+1) = F (s i)) : omegaGraph s ∈ M := by
  have hs (i) : s i ∈ M := by
    induction i with
    | zero => rwa [h0]
    | succ i ih => rw [hn]; exact hf.closed ih
  have ht := orbit_term h hf ha hs h0 hn ((first M 0).num h)
  obtain ⟨g,hg,he⟩ := ht.graph_mem h h.infinity
  have eq : g = omegaGraph s := by
    apply ZFSet.ext
    intro z
    rw [he,mem_omegaGraph]
    constructor
    · rintro ⟨x,hx,heq⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by simpa only [num_nat] using heq⟩
    · rintro ⟨i,rfl⟩
      exact ⟨nat i,nat_mem_omega _,by simp⟩
  rwa [← eq]

end Idempotent_Ultrafilters.Universe
