module

public import Idempotent_Ultrafilters.UniverseDiagonal

/-! # Replaying a path from a coded sequence of labels

The state need not be a real. A transition table is a functional graph
on ordered pairs of states and labels. Only the transitions actually
traversed are required to be present in the table.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {g a : V} {r s : ℕ → V} {k : ℕ}

namespace Replay

def Record (M : Set V) (g a : V) (r : ℕ → V) (n : ℕ) (y t : V) :=
  ZFSet.pair (nat 0) a ∈ t ∧
    ∀ i : ℕ, ∀ x ∈ M, ZFSet.pair (nat i) x ∈ t →
      (i = n → x = y) ∧
      (i < n → ZFSet.pair (nat (i+1)) (applyGraph g (ZFSet.pair x (r i))) ∈ t)

theorem record_iff (h : TransitiveZF M) (hu : Functional g)
    (hs : ∀ i, s i ∈ M) (he : ∀ i, ZFSet.pair (ZFSet.pair (s i) (r i)) (s (i+1)) ∈ g)
    (n : ℕ) (y : V) :
    (∃ t ∈ M, Record M g (s 0) r n y t) ↔ y = s n := by
  constructor
  · rintro ⟨t,_,hz,ht⟩
    have seen (i) (hi : i ≤ n) : ZFSet.pair (nat i) (s i) ∈ t := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        have next := (ht i (s i) (hs i) (ih (Nat.le_of_succ_le hi))).2 hi
        rwa [hu.apply_eq (he i)] at next
    exact ((ht n (s n) (hs n) (seen n le_rfl)).1 rfl).symm
  · rintro rfl
    obtain ⟨t,ht,hrec⟩ := finite_orbit h hs (n+1)
    refine ⟨t,ht,(hrec _ _).mpr ⟨Nat.zero_lt_succ _,rfl⟩,fun i x _ hx => ?_⟩
    obtain ⟨_,rfl⟩ := (hrec i x).mp hx
    exact ⟨fun hi => congrArg s hi,fun hi =>
      (hrec _ _).mpr ⟨Nat.succ_lt_succ hi,hu.apply_eq (he i)⟩⟩

theorem record_definable (h : TransitiveZF M) (hg : g ∈ M) (hu : Functional g)
    (ha : a ∈ M) (hr : omegaGraph r ∈ M)
    {n : Env k → ℕ} {y t : Env k → V}
    (hn : Number M n) (hy : Term M y) (ht : Term M t) :
    Definable M (fun v => Record M g a r (n v) (y v) (t v)) := by
  unfold Record
  apply ((Term.param (nat_mem_model h 0)).pair (Term.param ha) h |>.mem ht).and
  apply allNat h
  let i (v : Env (k+2)) := num (drop v 0)
  have hi : Number M i := ((first M k).num h).lift
  have hx := first M (k+1)
  have hlabel := Diagonal.term h hr hi
  have next := (Term.param hg).app (hx.pair hlabel h) h (fun _ _ => hu)
  have atEnd : Definable M (fun v : Env (k+2) => i v = n (drop (drop v))) :=
    (hi.eq hn.lift.lift).congr fun _ _ => nat_inj.eq_iff
  have beforeEnd : Definable M (fun v : Env (k+2) => i v < n (drop (drop v))) :=
    (hi.mem hn.lift.lift).congr fun _ _ => nat_mem
  have start := (hi.pair hx h).mem ht.weaken.weaken
  have finish := atEnd.imp (hx.eq hy.weaken.weaken)
  have step := beforeEnd.imp (((Number.succ hi h).pair next h).mem ht.weaken.weaken)
  apply (start.imp (finish.and step)).all.congr
  intro v _
  simp only [i,drop_cons,Fin.cons_zero]

/-- Replay with arbitrary sets as labels. The definition of the state
at a finite time uses only the initial state, the graph and the labels. -/
theorem sequence (h : TransitiveZF M) (hg : g ∈ M) (hu : Functional g)
    (hr : omegaGraph r ∈ M) (hs : s 0 ∈ M)
    (he : ∀ i, ZFSet.pair (ZFSet.pair (s i) (r i)) (s (i+1)) ∈ g) :
    omegaGraph s ∈ M := by
  have hm (i) : s i ∈ M := by
    cases i with
    | zero => exact hs
    | succ i => exact pair_value_mem h hg (he i)
  have term : Term M (fun v : Env 1 => s (num (v 0))) := by
    apply Term.of_graph fun _ _ => hm _
    have defn := record_definable h hg hu hs hr ((first M 0).num h).lift.lift
      (first M 1).weaken (first M 2)
    apply defn.ex.congr
    intro v _
    simp only [drop_cons,Fin.cons_zero]
    exact record_iff h hu hm he _ _
  obtain ⟨G,hG,hgraph⟩ := term.graph_mem h h.infinity
  have eq : G = omegaGraph s := by
    apply ZFSet.ext
    intro z
    rw [hgraph,mem_omegaGraph]
    constructor
    · rintro ⟨x,hx,heq⟩
      obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact ⟨i,by simpa only [num_nat] using heq⟩
    · rintro ⟨i,rfl⟩
      exact ⟨nat i,nat_mem_omega _,by simp⟩
  rwa [← eq]

end Replay

theorem replay (h : TransitiveZF M) {g : V} (hg : g ∈ M) (hu : Functional g)
    {r : ℕ → Set ℕ} (hr : omegaGraph (fun i => real (r i)) ∈ M)
    {s : ℕ → V} (hs : s 0 ∈ M)
    (he : ∀ i, ZFSet.pair (ZFSet.pair (s i) (real (r i))) (s (i+1)) ∈ g) :
    omegaGraph s ∈ M :=
  Replay.sequence h hg hu hr hs he

end Idempotent_Ultrafilters.Universe
