module

public import Idempotent_Ultrafilters.PartitionRows

/-!
# Locally constant row scheduling

Clopen eligibility of each candidate makes the first qualifying candidate
locally constant wherever some choice is possible. No hypothesis on rejected
runs outside the residual square is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter Set Topology

private theorem first_choice {α : Type} [Nonempty α] [Countable α]
    (P : Input → α → Prop)
    (hp : ∀ z i, ∀ᶠ w in 𝓝 z, P w i ↔ P z i) :
    ∃ f : Input → α, ∀ z, (∃ i, P z i) → P z (f z) ∧ ∀ᶠ w in 𝓝 z, f w = f z := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat α
  let R := fun z n => P z (e n)
  let k := fun z => if h : ∃ n, R z n then Nat.find h else 0
  refine ⟨fun z => e (k z), ?_⟩
  rintro z ⟨i,hi⟩
  obtain ⟨n,rfl⟩ := he i
  have h : ∃ n, R z n := ⟨n,hi⟩
  simp only [k, dite_eq_left h]
  refine ⟨Nat.find_spec h, ?_⟩
  have agree : ∀ᶠ w in 𝓝 z, ∀ i : Fin (Nat.find h + 1), R w i ↔ R z i :=
    eventually_all.mpr fun _ => hp _ _
  filter_upwards [agree] with w hw
  have hit : R w (Nat.find h) :=
    (hw ⟨_,Nat.lt_succ_self _⟩).mpr (Nat.find_spec h)
  have ex : ∃ n, R w n := ⟨_,hit⟩
  have le := Nat.find_min' ex hit
  have rev := Nat.find_min' h ((hw ⟨_,Nat.lt_succ_of_le le⟩).mp (Nat.find_spec ex))
  rw [dite_eq_left ex, le_antisymm le rev]

private theorem aligned_eventually (q : Frame) (z : Input) :
    ∀ᶠ w in 𝓝 z, Aligned q w ↔ Aligned q z := by
  have h : ∀ᶠ w in 𝓝 z, ∀ j, Fits (q.a j) (coord w j) ↔ Fits (q.a j) (coord z j) := by
    refine eventually_all.mpr fun j => ?_
    have ht : Continuous (fun w : Input => coord w j) := by
      cases j
      · exact continuous_fst
      · exact continuous_snd
    by_cases hj : Fits (q.a j) (coord z j)
    · exact ((fits_open _).preimage ht).eventually_mem hj |>.mono
        fun _ hw => iff_of_true hw hj
    · exact ((fits_closed _).preimage ht).isOpen_compl.eventually_mem hj |>.mono
        fun _ hw => iff_of_false hw hj
  exact h.mono fun _ hw => forall_congr' hw

/-- A run that is locally constant at every finite stage on every input
satisfying the extension property. -/
theorem stable_scheduler (T : Test) :
    ∃ f : Pick, ∀ z, Generic T z →
      Advances T z f ∧ ∀ k, ∀ᶠ w in 𝓝 z, run f k w = run f k z := by
  have h (p : Frame) (n : ℕ) := first_choice (fun z q => Next T p n q ∧ Aligned q z)
    (fun z q => (aligned_eventually q z).mono fun _ e => and_congr_right fun _ => e)
  choose f hf using h
  refine ⟨f,fun z hz => ?_⟩
  have stable (p : Frame) (n : ℕ) (hp : Ready T p) (ha : Aligned p z) :=
    hf p n z (advance hz hp ha n)
  have adv : Advances T z f := fun p n hp ha => (stable p n hp ha).1
  refine ⟨adv, ?_⟩
  intro k
  induction k with
  | zero =>
    filter_upwards [(stable start 0 (ready_start T) (aligned_start z)).2] with w hw
    simp only [run,hw]
  | succ k ih =>
    have v := run_valid adv k
    let t := run f k z
    filter_upwards [ih, (stable t.1 t.2.n v.1 v.2.1).2,
      (stable t.2 (f t.1 t.2.n z).n v.2.2.1 v.2.2.2.1).2] with w e a b
    change roll f (run f k w) w = roll f t z
    rw [show run f k w = t from e]
    simp only [roll,a,b]

/-- At stage i+1 the corresponding lane has decided at least i+1 rows.
The same formula gives a total readout for arbitrary (possibly invalid)
runs; only the generic inputs are used. -/
def realized (p : ℕ → Frame) (j : Bool) : Bits :=
  fun i => bit (readRow ((p (i+1)).a j) i.unpair.1) i.unpair.2

def display (f : Pick) (b j : Bool) (z : Input) : Input :=
  (realized (lane f z b) j, predict (lane f z b) j)

theorem continuous_display {f : Pick} {z : Input}
    (hs : ∀ k, ∀ᶠ w in 𝓝 z, run f k w = run f k z) (b j : Bool) :
    ContinuousAt (display f b j) z := by
  have lane_eq (k : ℕ) : ∀ᶠ w in 𝓝 z, lane f w b k = lane f z b k := by
    filter_upwards [hs k] with w hw
    simp only [lane,hw]
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [lane_eq (i+1)] with w hw
    simp only [realized,hw]
  · apply continuousAt_pi.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [lane_eq (i+1)] with w hw
    simp only [predict,hw]

/-- The displayed first track really is the limit of the finite blocks. -/
theorem realized_spec {p : ℕ → Frame} {z : Input} {T : Test}
    (hn : ∀ k, ∃ cut, Next T (p k) cut (p (k+1)))
    (ha : ∀ k, Aligned (p k) z) (j : Bool) :
    (∀ D V, TailRule D V →
      (D (support (realized p j)) ↔ {i | coord z j i = true} ∈ V)) ∧
    ∀ n k : ℕ, k < ((p n).a j).length →
      (k ∈ support (realized p j) ↔ k ∈ sample ((p n).a j)) := by
  choose cut step using hn
  have hl : StrictMono (fun k => ((p k).a j).length) :=
    strictMono_nat_of_lt_succ fun k => ((step k).2.2 j).2.2.2.1
  obtain ⟨A,hA,lim⟩ := realize (a := fun k => (p k).a j)
    (fun k => ((step k).2.2 j).1) hl.id_le (fun k => ha k j)
  have e : support (realized p j) = A := by
    ext k
    exact (lim (k+1) k (hl.id_le _)).symm
  rw [e]
  exact ⟨hA,lim⟩

end Idempotent_Ultrafilters.Rows
