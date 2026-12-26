module

public import Idempotent_Ultrafilters.RawCert

/-!
# Ground definitions of forcing for first-order formulas

The ground predicate is defined by recursion on formulas. In the
existential clause the name witnessing the formula can depend on the
strengthening of the condition. Correctness reduces entirely to the two
atomic tests, independently of any choice of generic filter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

structure Atoms : Prop where
  eq : ∀ (p : P) x, x ∈ M → ∀ y ∈ M, S.certified (S.code p) x y ↔
    ((S.unpack x).equality (S.unpack y)).forces p
  mem : ∀ (p : P) x, x ∈ M → ∀ y ∈ M, S.memberAt (S.code p) x y ↔
    ((S.unpack x).membership (S.unpack y)).forces p

def evaluate : {n : ℕ} → Formula n → (Fin n → V) → V → Prop
  | _, .eq i j, e, p => S.certified p (e i) (e j)
  | _, .mem i j, e, p => S.memberAt p (e i) (e j)
  | _, .neg φ, e, p => ∀ q ∈ S.carrier, S.refines q p → ¬ evaluate φ e q
  | _, .and φ ψ, e, p => evaluate φ e p ∧ evaluate ψ e p
  | _, .ex φ, e, p => ∀ q ∈ S.carrier, S.refines q p →
      ∃ r ∈ S.carrier, S.refines r q ∧ ∃ x ∈ M, evaluate φ (Fin.cons x e) r

theorem evaluate_def (h : TransitiveZF M) {n k : ℕ} (φ : Formula n)
    {p : Env k → V} {a : Env k → Fin n → V} (hp : Term M p)
    (ha : ∀ i, Term M fun v => a v i) :
    Definable M fun v => S.evaluate φ (a v) (p v) := by
  induction φ generalizing k with
  | eq i j => exact S.certified_def h hp (ha i) (ha j)
  | mem i j => exact S.memberAt_def h hp (ha i) (ha j)
  | and φ ψ ih jh => exact (ih hp ha).and (jh hp ha)
  | neg φ ih =>
    unfold evaluate
    apply Tower.ball h (Term.param S.inside)
    have q := first M k
    exact (S.test q hp.weaken).imp
      (ih (a := fun v => a (drop v)) q (fun i => (ha i).weaken)).neg
  | ex φ ih =>
    unfold evaluate
    apply Tower.ball h (Term.param S.inside)
    let q := first M k
    apply (S.test q hp.weaken).imp
    apply Tower.bex h (Term.param S.inside)
    let r := first M (k+1)
    apply (S.test r q.weaken).and
    have hu := ih (a := fun v : Env (k+3) => Fin.cons (v 0) (a (drop (drop (drop v)))))
      r.weaken (by
        intro i
        cases i using Fin.cases with
        | zero => exact first M (k+2)
        | succ j =>
          simpa only [Fin.cons_succ] using (ha j).weaken.weaken.weaken)
    exact hu.ex.congr fun _ _ => by simp only [drop_cons,Fin.cons_zero]

theorem unpack_cons {n : ℕ} (x : V) (e : Fin n → V) :
    (fun i => S.unpack ((Fin.cons x e : Fin (n+1) → V) i)) =
      (Fin.cons (S.unpack x) (fun i => S.unpack (e i)) : Fin (n+1) → Name P) := by
  funext i
  cases i using Fin.cases <;> simp

theorem evaluate_iff (hat : S.Atoms) {n : ℕ} (φ : Formula n)
    {e : Fin n → V} (he : ∀ i, e i ∈ M) (p : P) :
    S.evaluate φ e (S.code p) ↔
      (φ.compile S.names (fun i => S.unpack (e i))).forces p := by
  induction φ generalizing p with
  | eq i j => exact hat.eq p _ (he i) _ (he j)
  | mem i j => exact hat.mem p _ (he i) _ (he j)
  | and φ ψ ih jh =>
    rw [evaluate,Formula.compile,Assertion.forces_both,ih he p,jh he p]
  | neg φ ih =>
    rw [evaluate,Formula.compile,Assertion.forces_neg]
    constructor
    · intro hn q hq hφ
      exact hn _ (S.point q) ((S.law q p).mpr hq) ((ih he q).mpr hφ)
    · intro hn z hz he' hφ
      obtain ⟨q,rfl⟩ := (S.elements z).mp hz
      exact hn q ((S.law q p).mp he') ((ih he q).mp hφ)
  | ex φ ih =>
    rw [evaluate,Formula.forces_ex]
    have step (x : V) (hx : x ∈ M) (r : P) :=
      ih (e := Fin.cons x e) (Definable.cons_mem hx he) r
    simp only [unpack_cons] at step
    constructor
    · intro hq q hqp
      obtain ⟨z,hz,eq,x,hx,he'⟩ := hq _ (S.point q) ((S.law q p).mpr hqp)
      obtain ⟨r,rfl⟩ := (S.elements z).mp hz
      exact ⟨r,(S.law r q).mp eq,S.unpack x,⟨x,hx,rfl⟩,(step x hx r).mp he'⟩
    · intro hq z hz hzp
      obtain ⟨q,rfl⟩ := (S.elements z).mp hz
      obtain ⟨r,hr,_,⟨x,hx,rfl⟩,he'⟩ := hq q ((S.law q p).mp hzp)
      exact ⟨_,S.point r,(S.law r q).mpr hr,x,hx,(step x hx r).mpr he'⟩

end Idempotent_Ultrafilters.Universe.Site
