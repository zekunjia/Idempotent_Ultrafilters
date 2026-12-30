module

public import Idempotent_Ultrafilters.FullTypeDomain

/-! # Interpreting every finite-type expression by a definable graph -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.FullType

open ForcingName Higher.Lambda
open scoped Classical

noncomputable section

variable {M : Set V} {k : ℕ} {Γ Δ : Ctx} {σ τ : Ty}

def run (a f : V) : ℕ → V
  | 0 => a
  | i+1 => val (val f (nat i)) (run a f i)

theorem run_mem (h : TransitiveZF M) {a f : V} (ha : a ∈ M) (hf : f ∈ M)
    (i : ℕ) : run a f i ∈ M := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    exact (val_term h (val_term h (Term.param hf) (Term.param (nat_mem_model h i)))
      (Term.param ih)).closed Fin.elim0 (fun j => Fin.elim0 j)

def Check (M : Set V) (a f : V) (n : ℕ) (c s : V) : Prop :=
  ZFSet.pair (nat 0) a ∈ s ∧
  ∀ i : ℕ, ∀ x ∈ M, ZFSet.pair (nat i) x ∈ s →
    (i = n → x = c) ∧ (i < n → ZFSet.pair (nat (i+1)) (val (val f (nat i)) x) ∈ s)

theorem check_iff (h : TransitiveZF M) {a f : V} (ha : a ∈ M) (hf : f ∈ M)
    (n : ℕ) (c : V) : (∃ s ∈ M, Check M a f n c s) ↔ c = run a f n := by
  have hr := run_mem h ha hf
  constructor
  · rintro ⟨s,_,zero,next⟩
    have mem (i) (hi : i ≤ n) : ZFSet.pair (nat i) (run a f i) ∈ s := by
      induction i with
      | zero => exact zero
      | succ i ih => exact (next _ _ (hr i) (ih (Nat.le_of_succ_le hi))).2 hi
    exact ((next _ _ (hr n) (mem n le_rfl)).1 rfl).symm
  · rintro rfl
    obtain ⟨s,ms,e⟩ := finite_orbit h hr (n+1)
    refine ⟨s,ms,(e _ _).mpr ⟨Nat.zero_lt_succ _,rfl⟩,fun i x _ hx => ?_⟩
    obtain ⟨_,rfl⟩ := (e i x).mp hx
    exact ⟨fun hi => congrArg (run a f) hi,fun hi => (e _ _).mpr ⟨Nat.succ_lt_succ hi,rfl⟩⟩

theorem run_term (h : TransitiveZF M) {a f n : Env k → V}
    (ha : Term M a) (hf : Term M f) (hn : Term M n) :
    Term M (fun v => run (a v) (f v) (num (n v))) := by
  apply Term.of_graph (fun _ hv => run_mem h (ha.closed _ hv) (hf.closed _ hv) _)
  apply Definable.congr _ (fun v hv =>
    check_iff h (ha.closed _ (fun i => hv i.succ)) (hf.closed _ (fun i => hv i.succ))
      (num (n (drop v))) (v 0))
  apply Hierarchy.exValue
  have s := first M (k+1)
  have z := Term.param (n := k+2) (nat_mem_model h 0)
  apply (s.relation z ha.weaken.weaken h).and
  apply allNat h
  apply Hierarchy.allValue
  have i := ((first M (k+2)).num h).lift
  have t := (hn.num h).lift.lift.lift.lift
  have x := first M (k+3)
  have c := (first M k).weaken.weaken.weaken
  have a := s.weaken.weaken
  have step := val_term h (val_term h hf.weaken.weaken.weaken.weaken i) x
  exact (a.relation i x h).imp
    (((i.eq t).congr (fun _ _ => nat_inj.eq_iff) |>.imp (x.eq c)).and
      (((i.mem t).congr (fun _ _ => nat_mem)).imp (a.relation (Number.succ i h) step h)))

abbrev Values (Γ : Ctx) := (σ : Ty) → Var Γ σ → V

def nil : Values [] := fun _ i => nomatch i

def push (ρ : Values Γ) (σ : Ty) (a : V) : Values (σ :: Γ)
  | _, .zero => a
  | t, .succ i => ρ t i

def Valid (M : Set V) (ρ : Values Γ) := ∀ t i, ρ t i ∈ dom M t

theorem valid_nil (M : Set V) : Valid M nil := by
  intro t i
  cases i

theorem Valid.push {ρ : Values Γ} (r : Valid M ρ) {a : V} (ha : a ∈ dom M σ) :
    Valid M (push ρ σ a) := by
  intro t i
  cases i with
  | zero => exact ha
  | succ j => exact r _ j

abbrev Expr := Higher.Lambda.Term

/-- Indexed arithmetic symbols have no defining equations in the recursion-only
presentation; the combinatory language never invokes those cases. -/
def eval (M : Set V) : {Γ : Ctx} → {σ : Ty} → Expr Γ σ → Values Γ → V
  | _, _, .var i, ρ => ρ _ i
  | _, _, .app f x, ρ => val (eval M f ρ) (eval M x ρ)
  | _, _, .lam (σ := σ) (τ := τ) p, ρ => build M σ τ (fun a => eval M p (push ρ σ a))
  | _, _, .zero, _ => nat 0
  | _, _, .succ n, ρ => nat (num (eval M n ρ) + 1)
  | _, _, .prim _, _ => build M N N (fun _ => nat 0)
  | _, _, .bin _, _ => build M N R (fun _ => build M N N (fun _ => nat 0))
  | _, _, .recursor a f n, ρ => run (eval M a ρ) (eval M f ρ) (num (eval M n ρ))

def Params (M : Set V) (r : Env k → Values Γ) : Prop :=
  ∀ t i, Term M (fun v => r v t i)

theorem Valid.params (h : TransitiveZF M) {ρ : Values Γ} (r : Valid M ρ) :
    Params M (fun _ : Env k => ρ) :=
  fun t i => Term.param (h.transitive (dom_mem h t) (r t i))

theorem Params.bind {r : Env k → Values Γ} (d : Params M r) (σ : Ty) :
    Params M (fun v : Env (k+1) => push (r (drop v)) σ (v 0)) := by
  intro t i
  cases i with
  | zero => exact first M k
  | succ j => exact (d _ j).weaken

theorem eval_term (h : TransitiveZF M) (p : Expr Γ σ)
    {r : Env k → Values Γ} (d : Params M r) :
    Term M (fun v => eval M p (r v)) := by
  induction p generalizing k with
  | var i => exact d _ i
  | app f a ih jh => exact val_term h (ih d) (jh d)
  | lam p ih => exact build_term h _ _ _ (ih (d.bind _))
  | zero => exact Term.param (nat_mem_model h 0)
  | succ n ih => exact Number.succ ((ih d).num h) h
  | prim => exact build_term h N N (fun _ _ => nat 0) (Term.param (nat_mem_model h 0))
  | bin =>
    exact build_term h N R (fun _ _ => build M N N (fun _ => nat 0))
      (build_term h N N (fun _ _ => nat 0) (Term.param (nat_mem_model h 0)))
  | recursor a f n ih jh kh => exact run_term h (ih d) (jh d) (kh d)

theorem typed (h : TransitiveZF M) {ρ : Values Γ} (r : Valid M ρ) (p : Expr Γ σ) :
    eval M p ρ ∈ dom M σ := by
  induction p with
  | var i => exact r _ i
  | app f a ih jh => exact (eval_at (ih r) (jh r)).1
  | lam p ih =>
    apply build_arrow h (eval_term h p ((r.params h (k := 0)).bind _))
    exact fun _ ha => ih (r.push ha)
  | zero => exact nat_mem_omega 0
  | succ => exact nat_mem_omega _
  | prim => exact build_arrow h (Term.param (nat_mem_model h 0)) (fun _ _ => nat_mem_omega _)
  | bin =>
    have a := build_arrow (σ := N) (τ := N) (F := fun _ => nat 0)
      h (Term.param (nat_mem_model h 0)) (fun _ _ => nat_mem_omega 0)
    exact build_arrow h (Term.param ((arrow_iff.mp a).1.1)) (fun _ _ => a)
  | recursor a f n ih jh _ =>
    rw [eval]
    generalize num (eval M n ρ) = i
    induction i with
    | zero => exact ih r
    | succ i u => exact (eval_at (eval_at (jh r) (nat_mem_omega i)).1 u).1

def sat (M : Set V) : {Γ : Ctx} → Form Γ → Values Γ → Prop
  | _, .eq x y, r => eval M x r = eval M y r
  | _, .bot, _ => False
  | _, .imp p q, r => sat M p r → sat M q r
  | _, .and p q, r => sat M p r ∧ sat M q r
  | _, .all t p, r => ∀ a ∈ dom M t, sat M p (push r t a)
  | _, .ex t p, r => ∃ a ∈ dom M t, sat M p (push r t a)

theorem sat_def (h : TransitiveZF M) (p : Form Γ)
    {r : Env k → Values Γ} (d : Params M r) :
    Definable M (fun v => sat M p (r v)) := by
  induction p generalizing k with
  | eq x y => exact (eval_term h x d).eq (eval_term h y d)
  | bot =>
    exact ((Term.param (n := k) h.empty).eq (Term.param h.empty)).neg.congr
      (fun _ _ => by simp [sat])
  | imp _ _ ih jh => exact (ih d).imp (jh d)
  | and _ _ ih jh => exact (ih d).and (jh d)
  | all t p ih =>
    rw [show (fun v => sat M (.all t p) (r v)) =
      (fun v => ∀ a ∈ dom M t, sat M p (push (r v) t a)) from rfl]
    apply Tower.ball h (Term.param (dom_mem h t))
    exact ih (d.bind t)
  | ex t p ih =>
    rw [show (fun v => sat M (.ex t p) (r v)) =
      (fun v => ∃ a ∈ dom M t, sat M p (push (r v) t a)) from rfl]
    apply Tower.bex h (Term.param (dom_mem h t))
    exact ih (d.bind t)

end

end Idempotent_Ultrafilters.Universe.FullType
