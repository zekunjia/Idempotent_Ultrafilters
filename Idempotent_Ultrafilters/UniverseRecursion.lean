module

public import Idempotent_Ultrafilters.UniverseNumbers

/-! # Definability of iteration, addition and multiplication -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {k : ℕ} {M : Set V} {a b c : Env k → ℕ}

def Unary (M : Set V) (s : ℕ → ℕ) :=
  ∀ {d : ℕ} {f : Env d → ℕ}, Number M f → Number M (fun v => s (f v))

def Binary (M : Set V) (t : ℕ → ℕ → ℕ) :=
  ∀ {d : ℕ} {f g : Env d → ℕ}, Number M f → Number M g → Number M (fun v => t (f v) (g v))

theorem test_trace (h : TransitiveZF M) (ha : Number M a) (hb : Number M b) (hc : Number M c)
    {s : ℕ → ℕ} {t : ℕ → ℕ → ℕ} (hs : Unary M s) (ht : Binary M t)
    {x : Env k → V} (hx : Term M x) :
    Definable M (fun v => Trace s t (a v) (b v) (c v) (x v)) := by
  unfold Trace
  have hz : Number M (fun _ : Env k => 0) := Term.param (nat_mem_model h 0)
  apply (Number.seen hz (hs ha) hx h).and
  apply allNat h
  apply allNat h
  have hi := ((first M k).num h).lift
  have hj := (first M (k+1)).num h
  apply (Number.seen hi hj hx.weaken.weaken h).imp
  have eq (f g : Env (k+2) → ℕ) (hf : Number M f) (hg : Number M g) :
      Definable M fun v => f v = g v := (hf.eq hg).congr fun _ _ => nat_inj.eq_iff
  have lt := (hi.mem hb.lift.lift).congr
    (Q := fun v => num (drop v 0) < b (drop (drop v))) fun _ _ => nat_mem
  exact ((eq _ _ hi hb.lift.lift).imp (eq _ _ hj hc.lift.lift)).and
    (lt.imp (Number.seen (Number.succ hi h) (ht ha.lift.lift hj) hx.weaken.weaken h))

theorem iteration (h : TransitiveZF M)
    {s : ℕ → ℕ} {t : ℕ → ℕ → ℕ} (hs : Unary M s) (ht : Binary M t)
    (f : ℕ → ℕ → ℕ) (h₀ : ∀ i, f i 0 = s i)
    (hstep : ∀ i j, f i (j+1) = t i (f i j)) : Binary M f := by
  intro d u v hu hv
  apply Term.of_graph (fun _ _ => nat_mem_model h _)
  have hz := first M d
  have hg := test_trace h hu.lift.lift hv.lift.lift (hz.num h).lift hs ht (first M (d+1))
  apply ((hz.mem (Term.param h.infinity)).and hg.ex).congr
  intro w _
  simp only [drop_cons,Fin.cons_zero]
  rw [trace_iff h s t f h₀ hstep]
  constructor
  · rintro ⟨hw,he⟩
    exact (nat_num hw).symm.trans (congrArg nat he.symm)
  · intro he
    change w 0 = nat (f (u (drop w)) (v (drop w))) at he
    rw [he,num_nat]
    exact ⟨nat_mem_omega _,rfl⟩

theorem plus (h : TransitiveZF M) : Binary M (· + ·) :=
  iteration (s := id) (t := fun _ j => j+1) h (fun h' => h')
    (fun _ hj => Number.succ hj h) (· + ·) (fun _ => rfl) (fun _ _ => rfl)

theorem times (h : TransitiveZF M) : Binary M (· * ·) :=
  iteration (s := fun _ => 0) (t := fun i j => j+i) h
    (fun _ => Term.param (nat_mem_model h 0))
    (fun hi hj => plus h hj hi) (· * ·) Nat.mul_zero Nat.mul_succ

end Idempotent_Ultrafilters.Universe
