module

public import Idempotent_Ultrafilters.Frames

/-!
# Interleaving two systems of approximations

A chosen bound on one side gives a deadline on the other side. The chosen states
are countably valued and each choice has Baire-measurable fibres.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Rows

open Filter Set List

def start : Frame := ⟨0, fun _ => [], fun _ => [], fun _ => []⟩

theorem ready_start (T : Test) : Ready T start :=
  fun _ => ⟨dense_nil _, prefix_refl _, fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem aligned_start (z : Input) : Aligned start z := fun _ => fits_nil _

theorem pick_next (T : Test) :
    ∃ f : Frame → ℕ → Input → Frame, (∀ p n, Pieces (f p n)) ∧
      ∀ p n z, (∃ q, Next T p n q ∧ Aligned q z) →
        Next T p n (f p n z) ∧ Aligned (f p n z) z := by
  have h (p : Frame) (n : ℕ) (q : Frame) :
      BaireMeasurableSet {z | Next T p n q ∧ Aligned q z} := by
    by_cases hq : Next T p n q
    · simp only [hq, true_and]
      rw [show {z | Aligned q z} = ⋂ j, (fun z => coord z j) ⁻¹' {x | Fits (q.a j) x} by
        ext z; simp [Aligned]]
      apply BaireMeasurableSet.iInter
      intro j
      apply IsOpen.baireMeasurableSet
      apply (fits_open _).preimage
      cases j
      · exact continuous_fst
      · exact continuous_snd
    · simp only [hq, false_and, ofPred_false]
      exact isOpen_empty.baireMeasurableSet
  choose f hf hs using fun p n => select (fun z q => Next T p n q ∧ Aligned q z) (h p n)
  exact ⟨f,hf,hs⟩

abbrev Pick := Frame → ℕ → Input → Frame

def roll (f : Pick) (v : Frame × Frame) (z : Input) : Frame × Frame :=
  let p := f v.1 v.2.n z
  (p, f v.2 p.n z)

def run (f : Pick) : ℕ → Input → Frame × Frame
  | 0 => fun z => (start, f start 0 z)
  | k+1 => fun z => roll f (run f k z) z

theorem run_pieces {f : Pick} (h : ∀ p n, Pieces (f p n)) (k : ℕ) :
    Pieces (run f k) := by
  induction k with
  | zero =>
    exact Pieces.bind (h start 0) (g := fun q _ => (start,q))
      (fun q => Pieces.const _)
  | succ k ih =>
    apply Pieces.bind ih (g := roll f)
    intro v
    apply Pieces.bind (h v.1 v.2.n) (g := fun p z => (p, f v.2 p.n z))
    intro p
    exact Pieces.bind (h v.2 p.n) (g := fun q _ => (p,q)) (fun q => Pieces.const _)

def Valid (T : Test) (z : Input) (v : Frame × Frame) : Prop :=
  Ready T v.1 ∧ Aligned v.1 z ∧ Ready T v.2 ∧ Aligned v.2 z ∧ v.1.n < v.2.n

def Advances (T : Test) (z : Input) (f : Pick) : Prop :=
  ∀ p n, Ready T p → Aligned p z → Next T p n (f p n z) ∧ Aligned (f p n z) z

theorem run_valid {T : Test} {z : Input} {f : Pick} (h : Advances T z f) (k : ℕ) :
    Valid T z (run f k z) := by
  induction k with
  | zero =>
    have ha := h start 0 (ready_start _) (aligned_start _)
    exact ⟨ready_start _,aligned_start _,ha.1.1,ha.2,ha.1.2.1⟩
  | succ k ih =>
    have hp := h _ (run f k z).2.n ih.1 ih.2.1
    have hq := h _ (f (run f k z).1 (run f k z).2.n z).n ih.2.2.1 ih.2.2.2.1
    exact ⟨hp.1.1,hp.2,hq.1.1,hq.2,hq.1.2.1⟩

end Idempotent_Ultrafilters.Rows
