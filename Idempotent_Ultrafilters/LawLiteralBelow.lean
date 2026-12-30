module

public import Idempotent_Ultrafilters.LawLiteralNumbers

/-! # Definability of strict query descendants

A path is nonempty: a node alone is not a witness. All the
intermediate addresses can be collected in a single natural number.
The definition works on raw tables, independently of well-foundedness.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit

open ForcingName Track

variable {N W : Set V} {k : ℕ} {p : Env k → V} {i j : Env k → ℕ}

theorem strict_path {r : ℕ → ℕ → Prop} {a b : ℕ} :
    Relation.TransGen r a b ↔ ∃ c n : ℕ, entry c 0 = a ∧ entry c (n+1) = b ∧
      ∀ m ≤ n, r (entry c m) (entry c (m+1)) := by
  constructor
  · intro t
    induction t with
    | @single b h =>
      obtain ⟨c,_,e⟩ := node_exists (fun i => if i = 0 then a else b) 2
      refine ⟨c,0,by simp [e 0 (by decide)],by simp [e 1 (by decide)],?_⟩
      intro m hm
      obtain rfl := Nat.eq_zero_of_le_zero hm
      simpa [e 0 (by decide),e 1 (by decide)] using h
    | @tail b d _ h ih =>
      obtain ⟨c,n,x,y,o⟩ := ih
      obtain ⟨t,_,e⟩ := node_exists (fun i => if i ≤ n+1 then entry c i else d) (n+3)
      have eq (i : ℕ) (hi : i ≤ n+1) : entry t i = entry c i := by
        rw [e i (by omega),ite_eq_left hi]
      have last : entry t (n+1+1) = d := by
        rw [e _ (by omega),ite_eq_right (by omega)]
      refine ⟨t,n+1,(eq 0 (by omega)).trans x,last,?_⟩
      intro m hm
      rcases eq_or_lt_of_le hm with rfl|lt
      · rw [last,eq _ le_rfl,y]
        exact h
      rw [eq m hm,eq _ (by omega)]
      exact o m (by omega)
  · rintro ⟨c,n,rfl,rfl,d⟩
    induction n with
    | zero => exact .single (d _ le_rfl)
    | succ n ih =>
      exact (ih fun m hm => d _ (Nat.le_succ_of_le hm)).tail (d _ le_rfl)

theorem strict_def (h : TransitiveZF W) (hp : Term W p) (hi : Number W i) (hj : Number W j) :
    Definable W fun u => Relation.TransGen (edge (p u)) (j u) (i u) := by
  simp only [strict_path]
  apply exNat h
  apply exNat h
  have c := ((first W k).num h).lift
  have n := (first W (k+1)).num h
  apply (((entry_def h c (Layout.constant h 0)).eq hj.lift.lift).congr
    fun _ _ => nat_inj.eq_iff).and
  apply (((entry_def h c (n.succ h)).eq hi.lift.lift).congr fun _ _ => nat_inj.eq_iff).and
  apply allNat h
  have m := (first W (k+2)).num h
  exact (Diagonal.le m n.lift).imp (edge_def h hp.weaken.weaken.weaken
    (entry_def h c.lift m) (entry_def h c.lift (m.succ h)))

theorem below_def (h : TransitiveZF W) (hp : Term W p) (hi : Number W i) (hj : Number W j) :
    Definable W fun u =>
      Relation.TransGen (edge (p u)) (j u) (i u) ∧ 3 ≤ opcode (p u) (j u) :=
  (strict_def h hp hi hj).and (Diagonal.le (Layout.constant h 3) (opcode_term h hp hj))

theorem Program.below_def {P : Env k → Program N} (h : TransitiveZF W)
    (hp : Term W fun u => (P u).raw) (hi : Number W i) (hj : Number W j) :
    Definable W fun u => (P u).below (i u) (j u) :=
  Circuit.below_def h hp hi hj

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit
