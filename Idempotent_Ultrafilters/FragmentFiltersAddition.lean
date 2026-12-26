module

public import Idempotent_Ultrafilters.FragmentFiltersReal

/-! # Uniform numerical operations by finite computation records -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Filter

variable {n : ℕ} {a b c : Env n → ℕ} {x : Env n → V}

variable {z : ℕ → ℕ} {s : ℕ → ℕ → ℕ}

def NumExpr (f : ℕ → ℕ → ℕ) :=
  ∀ {n : ℕ} {a b : Env n → ℕ}, Expr (fun v => nat (a v)) →
    Expr (fun v => nat (b v)) → Expr fun v => nat (f (a v) (b v))

private theorem iteration_record
    (hz : ∀ {k : ℕ} {u : Env k → ℕ}, Expr (fun v => nat (u v)) → Expr fun v => nat (z (u v)))
    (hs : NumExpr s) (ha : Expr fun v => nat (a v)) (hb : Expr fun v => nat (b v))
    (hc : Expr fun v => nat (c v)) (hx : Expr x) :
    Test fun _ v => Universe.Trace z s (a v) (b v) (c v) (x v) := by
  unfold Universe.Trace
  apply (hx.relation (.nat 0) (hz ha)).and
  apply allNat
  apply allNat
  have i := (top n).num.weaken
  have j := (top (n+1)).num
  have t := hx.weaken.weaken
  apply (t.relation i j).imp
  apply Test.and
  · apply Test.imp
    · exact (i.eq hb.weaken.weaken).congr fun _ _ _ => nat_inj.eq_iff
    · exact (j.eq hc.weaken.weaken).congr fun _ _ _ => nat_inj.eq_iff
  · apply Test.imp
    · exact (i.mem hb.weaken.weaken).congr fun _ _ _ => nat_mem
    · exact t.relation i.succ (hs ha.weaken.weaken j)

theorem NumExpr.iterate
    (hz : ∀ {k : ℕ} {u : Env k → ℕ}, Expr (fun v => nat (u v)) → Expr fun v => nat (z (u v)))
    (hs : NumExpr s) (f : ℕ → ℕ → ℕ)
    (h₀ : ∀ i, f i 0 = z i) (hstep : ∀ i j, f i (j+1) = s i (f i j)) :
    NumExpr f := by
  intro n a b ha hb
  let Record (M : Set V) (v : Env n) (i : ℕ) :=
    ∃ x ∈ M, Universe.Trace z s (a v) (b v) i x
  have t : Test fun M (v : Env (n+1)) => Record M (drop v) (num (v 0)) := by
    unfold Record
    apply exValue
    exact iteration_record hz hs ha.weaken.weaken hb.weaken.weaken (top n).num.weaken (top (n+1))
  have valid : ∀ᶠ M in fragments, ∀ v, (∀ i, v i ∈ M) → ∃ i, Record M v i := by
    apply (exNat Record t).transfer
    intro M h v _
    exact ⟨_,(trace_iff h z s f h₀ hstep (a v) (b v) _).mpr rfl⟩
  apply Expr.of_graph _ (fun _ h _ _ => nat_mem_model h _)
  apply (((top n).mem Expr.omega).and t).congr'
  filter_upwards [valid] with M e v hv
  have sound (i : ℕ) (d : Record M (drop v) i) : f (a (drop v)) (b (drop v)) = i := by
    obtain ⟨x,_,base,step⟩ := d
    have aux (j : ℕ) (le : j ≤ b (drop v)) : seen x j (f (a (drop v)) j) := by
      induction j with
      | zero => rwa [h₀]
      | succ j ih =>
        rw [hstep]
        exact (step _ _ (ih (Nat.le_of_succ_le le))).2 le
    exact (step _ _ (aux _ le_rfl)).1 rfl
  constructor
  · rintro ⟨hw,d⟩
    exact (nat_num hw).symm.trans (congrArg nat (sound _ d).symm)
  · intro he
    obtain ⟨i,d⟩ := e (drop v) (fun j => hv j.succ)
    rw [he,num_nat,sound _ d]
    exact ⟨nat_mem_omega _,d⟩

theorem add : NumExpr (· + ·) :=
  NumExpr.iterate (z := id) (s := fun _ j => j+1) (fun h => h)
    (fun _ t => t.succ) (· + ·) (fun _ => rfl) (fun _ _ => rfl)

theorem mul : NumExpr (· * ·) :=
  NumExpr.iterate (z := fun _ => 0) (s := fun i j => j+i) (fun _ => Expr.nat 0)
    (fun i j => add j i) (· * ·) Nat.mul_zero Nat.mul_succ

end Idempotent_Ultrafilters.Universe.Fragment
