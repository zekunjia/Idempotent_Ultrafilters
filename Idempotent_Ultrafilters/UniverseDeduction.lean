module

public import Idempotent_Ultrafilters.UniverseLift

/-!
# Natural deduction for the membership language

An axiom with n free variables is read under every assignment to those
variables. Terms are just variables. The existential elimination rule
makes the fresh variable explicit by shifting both the open assumptions
and the conclusion. The proof of soundness needs only a nonempty domain.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

abbrev Theory := ∀ n : ℕ, Set (Formula n)

def Theory.Holds (T : Theory) (M : Set V) : Prop :=
  ∀ n (p : Formula n), p ∈ T n → ∀ v : Env n, (∀ i, v i ∈ M) → p.sat M v

namespace Deduction

variable {n m : ℕ}

def wk (p : Formula n) : Formula (n+1) := subst p Fin.succ

def inst (p : Formula (n+1)) (i : Fin n) : Formula n := subst p (Fin.cons i id)

def relabel (H : List (Formula n)) (u : Fin n → Fin m) : List (Formula m) :=
  H.map fun p => subst p u

def up (H : List (Formula n)) := relabel H Fin.succ

end Deduction

open Deduction in
inductive Deduction (T : Theory) : {n : ℕ} → List (Formula n) → Formula n → Prop where
  | ax {n H} {p : Formula n} : p ∈ T n → Deduction T H p
  | hyp {n H} {p : Formula n} : p ∈ H → Deduction T H p
  | weak {n H K} {p : Formula n} :
      H ⊆ K → Deduction T H p → Deduction T K p
  | rename {n m H} {p : Formula n} (u : Fin n → Fin m) :
      Deduction T H p → Deduction T (relabel H u) (subst p u)
  | discard {n H} {p : Formula n} :
      Deduction T (up H) (wk p) → Deduction T H p
  | conj {n H} {p q : Formula n} :
      Deduction T H p → Deduction T H q → Deduction T H (p.and q)
  | left {n H} {p q : Formula n} : Deduction T H (p.and q) → Deduction T H p
  | right {n H} {p q : Formula n} : Deduction T H (p.and q) → Deduction T H q
  | contra {n H} {p q : Formula n} :
      Deduction T H q → Deduction T H q.neg → Deduction T H p
  | neg {n H} {p q : Formula n} :
      Deduction T (p::H) q → Deduction T (p::H) q.neg → Deduction T H p.neg
  | classical {n H} {p : Formula n} : Deduction T H p.neg.neg → Deduction T H p
  | witness {n H} {p : Formula (n+1)} (i : Fin n) :
      Deduction T H (inst p i) → Deduction T H p.ex
  | obtain {n H} {p : Formula (n+1)} {q : Formula n} :
      Deduction T H p.ex → Deduction T (p::up H) (wk q) → Deduction T H q
  | refl {n H} (i : Fin n) : Deduction T H (.eq i i)
  | replace {n H} {i j : Fin n} (p : Formula (n+1)) :
      Deduction T H (.eq i j) → Deduction T H (inst p i) → Deduction T H (inst p j)

variable {T : Theory} {M : Set V}

namespace Deduction

variable {n m : ℕ} {H : List (Formula n)} {p : Formula n}

theorem sat_wk (p : Formula n) (a : V) (v : Env n) :
    (wk p).sat M (Fin.cons a v) ↔ p.sat M v := by
  rw [wk,sat_subst]
  have h : Fin.cons a v ∘ Fin.succ = v := by funext i; simp
  rw [h]

theorem sat_inst (p : Formula (n+1)) (i : Fin n) (v : Env n) :
    (inst p i).sat M v ↔ p.sat M (Fin.cons (v i) v) := by
  rw [inst,sat_subst]
  have h : v ∘ (Fin.cons i id : Fin (n+1) → Fin n) = Fin.cons (v i) v := by
    funext j
    cases j using Fin.cases <;> simp
  rw [h]

private theorem sat_up {v : Env n} (a : V) (d : ∀ q ∈ H, q.sat M v) :
    ∀ q ∈ up H, q.sat M (Fin.cons a v) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact (sat_wk _ _ _).mpr (d p hp)

private theorem sat_cons {v : Env n} (a : p.sat M v) (d : ∀ q ∈ H, q.sat M v) :
    ∀ q ∈ p::H, q.sat M v := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact a
  exact d _ h

theorem sound (d : Deduction T H p) (ne : M.Nonempty) (ht : T.Holds M)
    {v : Env n} (hv : ∀ i, v i ∈ M) (hh : ∀ q ∈ H, q.sat M v) : p.sat M v := by
  induction d with
  | ax a => exact ht _ _ a _ hv
  | hyp a => exact hh _ a
  | weak sub _ ih => exact ih hv (fun q hq => hh q (sub hq))
  | rename u _ ih =>
    apply (sat_subst _ _ _).mpr
    apply ih (fun i => hv (u i))
    intro q hq
    exact (sat_subst _ _ _).mp (hh _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  | discard _ ih =>
    obtain ⟨a,ha⟩ := ne
    exact (sat_wk _ a _).mp (ih (Definable.cons_mem ha hv) (sat_up a hh))
  | conj _ _ ih jh => exact ⟨ih hv hh,jh hv hh⟩
  | left _ ih => exact (ih hv hh).1
  | right _ ih => exact (ih hv hh).2
  | contra _ _ ih jh => exact False.elim (jh hv hh (ih hv hh))
  | neg _ _ ih jh =>
    intro hp
    have e := sat_cons hp hh
    exact jh hv e (ih hv e)
  | classical _ ih => exact Classical.byContradiction (ih hv hh)
  | witness i _ ih => exact ⟨_,hv i,(sat_inst _ _ _).mp (ih hv hh)⟩
  | obtain _ _ ih jh =>
    obtain ⟨a,ha,hp⟩ := ih hv hh
    exact (sat_wk _ a _).mp (jh (Definable.cons_mem ha hv) (sat_cons hp (sat_up a hh)))
  | refl => rfl
  | replace p _ _ ih jh =>
    rw [sat_inst,← show _ = _ from ih hv hh]
    exact (sat_inst _ _ _).mp (jh hv hh)

end Deduction

/-- Closed proofs, with only the theory's axioms available. -/
def Provable (T : Theory) (p : Formula 0) : Prop := Deduction T [] p

def Theory.Consistent (T : Theory) : Prop :=
  ¬ ∃ p : Formula 0, Provable T p ∧ Provable T p.neg

variable {p : Formula 0}

theorem Provable.sound_nonempty (d : Provable T p) (ne : M.Nonempty) (ht : T.Holds M) :
    p.sat M Fin.elim0 :=
  Deduction.sound d ne ht (fun i => Fin.elim0 i) (by simp)

theorem Provable.sound (d : Provable T p) (h : TransitiveZF M) (ht : T.Holds M) :
    p.sat M Fin.elim0 :=
  d.sound_nonempty ⟨_,h.infinity⟩ ht

theorem not_provable_of_countermodel (h : TransitiveZF M) (ht : T.Holds M)
    (bad : ¬ p.sat M Fin.elim0) : ¬ Provable T p :=
  fun d => bad (d.sound h ht)

theorem not_provable_neg_of_model (h : TransitiveZF M) (ht : T.Holds M)
    (good : p.sat M Fin.elim0) : ¬ Provable T p.neg :=
  fun d => d.sound h ht good

theorem Theory.Holds.consistent (ht : T.Holds M) (h : TransitiveZF M) : T.Consistent := by
  rintro ⟨q,d,e⟩
  exact e.sound h ht (d.sound h ht)

end Idempotent_Ultrafilters.Universe
