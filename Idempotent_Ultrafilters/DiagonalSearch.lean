module

public import Mathlib.Computability.RecursiveIn
public import Mathlib.Data.Nat.Find

/-! # Total searches and iteration relative to a numerical oracle -/

@[expose] public section

namespace Idempotent_Ultrafilters

namespace Cantor.Diagonal

def Total (o f : ℕ → ℕ) :=
  Nat.RecursiveIn {fun n => Part.some (o n)} (fun n => Part.some (f n))

namespace Total

variable {o f g : ℕ → ℕ}

theorem iff_computableIn :
    Total o f ↔ ComputableIn {fun n => Part.some (o n)} f :=
  RecursiveIn.iff_nat.symm

theorem prim (p : Primrec f) : Total o f :=
  iff_computableIn.mpr p.computableIn

theorem ask : Total o o :=
  Nat.RecursiveIn.oracle _ (Set.mem_singleton _)

theorem comp (a : Total o f) (b : Total o g) : Total o (fun n => f (g n)) :=
  (Nat.RecursiveIn.comp a b).of_eq_tot fun n => by simp

theorem pair (a : Total o f) (b : Total o g) : Total o (fun n => Nat.pair (f n) (g n)) :=
  (Nat.RecursiveIn.pair a b).of_eq_tot fun n => by simp [Seq.seq]

theorem binary {u : ℕ → ℕ → ℕ} (p : Primrec₂ u) (a : Total o f) (b : Total o g) :
    Total o (fun n => u (f n) (g n)) := by
  have t : Primrec (fun n : ℕ => u n.unpair.1 n.unpair.2) :=
    p.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  simpa only [Nat.unpair_pair] using (prim t).comp (a.pair b)

theorem least {u : ℕ → ℕ → ℕ}
    (a : Total o fun n => u n.unpair.1 n.unpair.2) (h : ∀ i, ∃ j, u i j = 0) :
    Total o (fun i => Nat.find (h i)) := by
  refine (Nat.RecursiveIn.rfind a).of_eq_tot fun n => Nat.mem_rfind.mpr ⟨?_,?_⟩
  · simp [Nat.find_spec (h n)]
  · intro j hj
    simp [Nat.find_min (h n) hj]

theorem iterate {u : ℕ → ℕ → ℕ} (init : ℕ)
    (a : Total o fun n => u n.unpair.1 n.unpair.2) :
    Total o (fun n => Nat.rec init u n) := by
  have b : Total o (fun n => u n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
    a.comp (prim (Primrec.snd.comp Primrec.unpair))
  have t : Total o (fun n => Nat.rec init u n.unpair.2) := by
    have z : Total o (fun _ => init) := prim (Primrec.const _)
    refine (Nat.RecursiveIn.prec z b).of_eq_tot fun n => ?_
    generalize n.unpair = x
    rcases x with ⟨k,m⟩
    induction m with
    | zero => exact Part.mem_some _
    | succ m ih =>
      exact Part.mem_bind_iff.mpr ⟨_,ih,by simp⟩
  simpa only [Nat.unpair_pair,id_eq] using t.comp
    ((prim (Primrec.const 0)).pair (prim Primrec.id))

end Total
end Cantor.Diagonal

end Idempotent_Ultrafilters
