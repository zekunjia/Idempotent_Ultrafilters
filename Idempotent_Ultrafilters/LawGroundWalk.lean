module

public import Idempotent_Ultrafilters.LawGroundTree

/-! # Internal traversal of an arbitrary numbered transition system -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

noncomputable def run (s : ℕ → ℕ → ℕ) (a : ℕ) : List ℕ → ℕ
  | [] => a
  | n :: l => s (run s a l) n

theorem path_succ (n : ℕ) :
    Encoding.path (n+2) = n.unpair.1 :: Encoding.path (n.unpair.2+1) := by
  have e : Encoding.extend (n.unpair.2+1) n.unpair.1 = n+2 := by
    rw [extend_eq,Nat.add_sub_cancel,Nat.pair_unpair]
  exact e ▸ Encoding.path_extend (n.unpair.2+1) n.unpair.1

noncomputable def prev (x : ℕ) :=
  Nat.pair x.unpair.1 ((x.unpair.2-2).unpair.2+1)

noncomputable def update (s : ℕ → ℕ → ℕ) (x : ℕ) (y : V) :=
  if 2 ≤ x.unpair.2 then s (num (readAt y (prev x))) (x.unpair.2-2).unpair.1
  else x.unpair.1

noncomputable def machine (h : TransitiveZF N) {s : ℕ → ℕ → ℕ} (hs : Binary N s) :
    InternalFold.Rules N where
  needs x y := x.unpair.2 < y.unpair.2
  step x y := nat (update s x y)
  edge a b := ((split_term h a).2.mem (split_term h b).2).congr fun _ _ => nat_mem
  operation a b := by
    obtain ⟨x,y⟩ := split_term h a
    obtain ⟨p,q⟩ := split_term h (back_term h (back_term h y))
    exact branch (Diagonal.le (constant h 2) y)
      (hs ((b.readAt (pair_term h x (q.succ h)) h).num h) p) x
  restrict x f _ g _ eq := by
    unfold update
    split
    · rename_i e
      have p : (prev x).unpair.2 < x.unpair.2 := by
        simp only [prev,Nat.unpair_pair]
        have := Nat.unpair_right_le (x.unpair.2-2)
        omega
      rw [eq _ p]
    · rfl
  founded := (measure (fun x : ℕ => x.unpair.2)).wf

theorem run_internal (h : TransitiveZF N) {s : ℕ → ℕ → ℕ} (hs : Binary N s) :
    Binary N fun x y => run s x (Encoding.path y) := by
  obtain ⟨f,m,t⟩ := (machine h hs).solution h
  have e (x y : ℕ) : f (Nat.pair x y) = nat (run s x (Encoding.path y)) := by
    induction y using Nat.strong_induction_on with
    | ind y ih =>
      have w := t (Nat.pair x y)
      change _ = nat (update s _ _) at w
      rw [w]
      match y with
      | 0 | 1 => simp [update,Encoding.path,run]
      | n+2 =>
        have a := ih (n.unpair.2+1) (by have := Nat.unpair_right_le n; omega)
        simp [update,prev,a,path_succ,run]
  intro k a b x y
  have g := (Term.param m).readAt (pair_term h x y) h
  simpa only [readAt_graph,e] using g

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
