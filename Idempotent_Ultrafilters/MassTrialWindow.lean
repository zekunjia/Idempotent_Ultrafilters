module

public import Idempotent_Ultrafilters.MassTrial
public import Idempotent_Ultrafilters.MassTrialRead
public import Idempotent_Ultrafilters.MassActiveTurn

/-!
# Finite patterns for a single new answer label

Only the fresh bits are frozen. The old answer bits and all translated
row tests are read on streams of the old algebra. Finite conjunction
over the requested coordinates and disjunction over times then give
an increasing stream for each pattern.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName
open scoped Classical

variable {M : Set V} {H B U F t : V} {w : V → ℝ}

namespace TrialPattern

abbrev Index (F : V) := {a : V // a ∈ F}
abbrev Pattern (F : V) := Index F → Bool

noncomputable def actual (F x : V) : Pattern F := fun a => if a.val ∈ x then true else false

def answer (t : V) (b : Pattern F) (a : Index F) (x : V) : Prop :=
  if rightPart a.val = t then b a = true else a.val ∈ x

def check (M : Set V) (H t : V) (b : Pattern F) (m i : ℕ) (x : V) :=
  ∀ a : Index F, answer t b a x ↔
    turn M H (leftPart a.val) x ∈ readAt (row M (coords M H) (rightPart a.val) m) i

def test (M : Set V) (H t U : V) (k : ℕ) (b : Pattern F) (n i : ℕ) (x : V) :=
  ∃ m ≤ n, k ≤ m ∧ nat m ∈ U ∧ check M H t b m i x

theorem actual_check (M : Set V) (H t F : V) (m i : ℕ) (x : V) :
    check M H t (actual F x) m i x ↔ Test M H F m i x := by
  have eq (a : Index F) : answer t (actual F x) a x ↔ a.val ∈ x := by
    unfold answer
    split <;> simp [actual]
  simp only [check,eq]
  exact ⟨fun e a ha => e ⟨a,ha⟩,fun e a => e _ a.property⟩

variable (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (sb : B ⊆ H)
  (hw : Charge M (world M H) w) (iv : Invariant M H B w)

/-- The old charge space with all coordinates present, but with only
the old labels available for stream approximations. -/
def space (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M) (hw : Charge M (world M H) w) :
    Space M := ⟨world M H,active M H B,w,h,active_alg h mh mb,hw⟩

include sb iv in
theorem translated {g c : V} (hg : g ∈ masks M) (mc : c ∈ M)
    (r : Ready M H B w c) (m : ℕ) :
    (space h mh mb hw).Readable (fun i x =>
      turn M H g x ∈ readAt (row M (coords M H) c m) i) := by
  let d := space h mh mb hw
  let u := d.pullShift (turn_map h mh hg) (turn_into h mh hg)
    (fun _ ex => turn_involution h hg ex) (fun _ ea => turn_active h mh sb hg ea) (iv g hg)
  have a : d.Event (row M (coords M H) c m) :=
    ⟨(row_term h (Term.param (coords_mem h mh)) (Term.param mc)
      (m := fun _ => m) (Term.param (nat_mem_model h m))).closed Fin.elim0
        (fun i => Fin.elim0 i),r m⟩
  refine ⟨_,(Space.Reads.atom (u.event a)).congr ?_ (fun _ _ => Iff.rfl)⟩
  intro i x hx
  rw [Space.Shift.readAt_act]
  exact mem_inverse.trans (and_iff_right hx)

include sb iv in
theorem readable [Finite (Index F)] (ht : t ∈ H)
    (old : ∀ c ∈ B, Ready M H B w c) (new : Ready M H B w t)
    (sub : F ⊆ ZFSet.prod (masks M) (insert t B))
    (U : V) (k : ℕ) (b : Pattern F) (n : ℕ) :
    (space h mh mb hw).Readable (test M H t U k b n) := by
  let d := space h mh mb hw
  have rowTest (m : ℕ) : d.Readable (check M H t b m) := by
    unfold check
    apply Space.Readable.all
    intro a
    obtain ⟨g,hg,c,hc,e⟩ := ZFSet.mem_prod.mp (sub a.property)
    have el : leftPart a.val = g := by rw [e,leftPart_pair]
    have er : rightPart a.val = c := by rw [e,rightPart_pair]
    have hr : c ∈ H ∧ Ready M H B w c := by
      rcases ZFSet.mem_insert_iff.mp hc with rfl|hc
      · exact ⟨ht,new⟩
      · exact ⟨sb hc,old c hc⟩
    apply Space.Readable.iff
    · by_cases fresh : c = t
      · apply (Space.Readable.pure d (b a = true)).congr
        intro i x _
        rw [answer,er,ite_eq_left fresh]
      · have prev := (ZFSet.mem_insert_iff.mp hc).resolve_left fresh
        have act : bit M (coords M H) a.val ∈ d.C := by
          rw [e]
          exact bit_supported h (coords_mem h mh) (pair_coords hg hr.1) (pair_coords hg prev)
        apply (Space.Readable.atom act).congr
        intro i x hx
        change x ∈ internalPower M (coords M H) at hx
        rw [mem_bit,and_iff_right hx,answer,er,ite_eq_right fresh]
    · simp only [el,er]
      exact translated h mh mb sb hw iv hg (h.transitive mh hr.1) hr.2 m
  let I := {m : Fin (n+1) // k ≤ m.val ∧ nat m.val ∈ U}
  apply (Space.Readable.some (R := fun a : I => check M H t b a.val.val)
    (fun a => rowTest a.val.val)).congr
  intro i x _
  constructor
  · rintro ⟨a,e⟩
    exact ⟨_,Nat.le_of_lt_succ a.val.isLt,a.property.1,a.property.2,e⟩
  · rintro ⟨m,mn,km,mu,e⟩
    exact ⟨⟨⟨m,Nat.lt_succ_of_le mn⟩,km,mu⟩,e⟩

end TrialPattern

open TrialPattern in
theorem trial_window (h : TransitiveZF M) (mh : H ∈ M) (mb : B ∈ M)
    (sb : B ⊆ H) (ht : t ∈ H) (_fresh : t ∉ B)
    (hw : Charge M (world M H) w) (iv : Invariant M H B w)
    (old : ∀ c ∈ B, Ready M H B w c) (new : Ready M H B w t)
    (fin : FiniteV F) (sub : F ⊆ ZFSet.prod (masks M) (insert t B)) (mu : U ∈ M) (k : ℕ) :
    ∃ ι : Type 1, Finite ι ∧
      Nonempty (Window M (world M H) (active M H B) w (trial M H F U k) ι) := by
  let _ : Finite (Index F) := (show {a | a ∈ F}.Finite from fin).to_subtype
  have mf : F ∈ M := by
    apply finiteV_mem h fin
    intro a ha
    obtain ⟨g,hg,c,hc,rfl⟩ := ZFSet.mem_prod.mp (sub ha)
    exact ordered_mem h (h.transitive (masks_mem h) hg)
      (h.transitive (insert_mem h (h.transitive mh ht) mb) hc)
  choose T t' ev read _ using fun (b : Pattern F) (n : ℕ) =>
    readable h mh mb sb hw iv ht old new sub U k b n
  refine ⟨Pattern F,inferInstance,⟨⟨actual F,t',fun b n => (ev b n).2,?_,?_,?_⟩⟩⟩
  · intro b n m nm i x hx
    obtain ⟨ex,j,jn,rest⟩ := (read b n i x).mp hx
    exact (read b m i x).mpr ⟨ex,j,jn.trans nm,rest⟩
  · intro n i
    exact (trial_term h mh (Term.param mf) (Term.param mu) (k := fun _ => k)
      (n := fun _ => n) (i := fun _ => i) (Term.param (nat_mem_model h k))
      (Term.param (nat_mem_model h n)) (Term.param (nat_mem_model h i))).closed
        Fin.elim0 (fun i => Fin.elim0 i)
  · intro n i x
    rw [mem_trial,read]
    change _ ↔ x ∈ world M H ∧ x ∈ world M H ∧ test M H t U k (actual F x) n i x
    simp only [test,actual_check,and_self_left]

end Idempotent_Ultrafilters.Universe.Mass
