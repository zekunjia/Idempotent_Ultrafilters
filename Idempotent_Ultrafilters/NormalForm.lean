module

public import Idempotent_Ultrafilters.Primary

/-!
# Syntactic normalization without changing the parameter

A numerical term can be reindexed under the two binders in the recursion
step. This lets us bring all quantifiers outside Boolean combinations and
insert dummy quantifiers, leaving the original real parameter and every
free variable unchanged. The quantifier-free matrix needs just one query.
-/

@[expose] public section

open Filter

namespace Idempotent_Ultrafilters

namespace Primary

/-- Skip a block of variables while retaining the leading slots. -/
def skip (a b i : ℕ) : ℕ := if i < a then i else i + b

/-- The assignment on the right supplies the original values at new positions. -/
def Embeds (σ : ℕ → ℕ) (v w : List ℕ) : Prop :=
  ∀ i, w.getD (σ i) 0 = v.getD i 0

theorem Embeds.skip_slot (u v w : List ℕ) :
    Embeds (skip u.length v.length) (u ++ w) (u ++ v ++ w) := by
  intro i
  simp only [List.getD_eq_getElem?_getD, skip]
  split
  next h =>
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h,
      List.getElem?_append_left h]
  next h =>
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega),
      List.length_append, Nat.add_sub_add_right]

theorem Embeds.cons {σ : ℕ → ℕ} {v w : List ℕ} (h : Embeds σ v w) (i : ℕ) :
    Embeds (Nat.casesOn · 0 fun n => σ n + 1) (i :: v) (i :: w) := by
  rintro (_ | j)
  · rfl
  · exact h j

namespace Term

def rename (σ : ℕ → ℕ) : Term → Term
  | zero => zero
  | succ t => succ (t.rename σ)
  | arg i => arg (σ i)
  | input t => input (t.rename σ)
  | param t => param (t.rename σ)
  | pair t u => pair (t.rename σ) (u.rename σ)
  | iter b s k =>
    iter (b.rename σ) (s.rename (fun i => Nat.casesOn i 0 fun n =>
      Nat.casesOn n 1 fun j => σ j + 2)) (k.rename σ)

theorem eval_rename (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ)
    {σ : ℕ → ℕ} {v w : List ℕ} (h : Embeds σ v w) :
    (t.rename σ).eval x B w = t.eval x B v := by
  induction t generalizing σ v w with
  | zero => rfl
  | arg i => exact h i
  | succ t ih | input t ih | param t ih => simp only [eval, rename, ih h]
  | pair t u ht hu => simp only [eval, rename, ht h, hu h]
  | iter b s k hb hs hk =>
    rw [rename, eval, eval, hb h, hk h]
    have he : ∀ i y, (s.rename (fun i => Nat.casesOn i 0 fun n =>
        Nat.casesOn n 1 fun j => σ j + 2)).eval x B (i :: y :: w) =
        s.eval x B (i :: y :: v) := by
      intro i y
      apply hs
      rintro (_ | _ | j)
      · rfl
      · rfl
      · exact h j
    simp only [he]

/-- Rename only the free variables, leaving the query coordinate in place. -/
def pull (t : Term) (σ : ℕ → ℕ) := t.rename (Nat.casesOn · 0 fun n => σ n + 1)

theorem query_pull (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ)
    {σ : ℕ → ℕ} {v w : List ℕ} (h : Embeds σ v w) :
    (t.pull σ).query x B w = t.query x B v := by
  funext i
  simp only [query, pull, eval_rename t x B (h.cons i)]

def nonzero (t : Term) := iter zero (succ zero) t

def opp (t : Term) := iter (succ zero) zero t

def both (t u : Term) := iter u (succ zero) t

def sub (t u : Term) := iter t (iter zero (arg 0) (arg 1)) u

def eqCode (t u : Term) := both (t.sub u) (u.sub t)

theorem eval_sub (t u : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    (t.sub u).eval x B v = t.eval x B v - u.eval x B v := by
  rw [sub, eval]
  change Nat.rec (motive := fun _ => ℕ) (t.eval x B v)
    (fun _ y => Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => n) y) (u.eval x B v) = _
  induction u.eval x B v with
  | zero => rfl
  | succ i ih =>
    rw [Nat.sub_succ, ← ih]
    have hp (a : ℕ) :
        Nat.rec (motive := fun _ => ℕ) 0 (fun n _ => n) a = Nat.pred a := by
      cases a <;> rfl
    exact hp _

theorem eval_both (t u : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    (t.both u).eval x B v = 0 ↔ t.eval x B v = 0 ∧ u.eval x B v = 0 := by
  rw [both, eval]
  cases t.eval x B v <;> simp [eval]

theorem eval_eqCode (t u : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    (t.eqCode u).eval x B v = 0 ↔ t.eval x B v = u.eval x B v := by
  rw [eqCode, eval_both, eval_sub, eval_sub]
  omega

theorem eval_opp (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    t.opp.eval x B v = 0 ↔ ¬ t.eval x B v = 0 := by
  rw [opp, eval]
  cases t.eval x B v <;> simp [eval]

theorem eval_nonzero (t : Term) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    t.nonzero.eval x B v = digit (decide (t.eval x B v = 0)) := by
  rw [nonzero, eval]
  cases t.eval x B v <;> rfl

end Term

def Formula.matrix : Formula → Term
  | .equal a b => (a.eqCode b).rename Nat.succ
  | .ask t => t
  | .neg f => f.matrix.opp
  | .ex f => f.matrix
  | .conj f g =>
    (f.matrix.pull (skip 0 g.quantifiers.length)).both
      (g.matrix.pull (skip g.quantifiers.length f.quantifiers.length))

private theorem both_mem (a b : Term) (U : Ultrafilter ℕ) (x : ℕ → Bool)
    (B : ℕ → ℕ) (v : List ℕ) :
    (support (a.query x B v) ∈ U ∧ support (b.query x B v) ∈ U) ↔
      support ((a.both b).query x B v) ∈ U := by
  have hi : support ((a.both b).query x B v) =
      support (a.query x B v) ∩ support (b.query x B v) := by
    ext i
    simp [support, Term.query, Term.eval_both]
  rw [hi]
  exact inter_mem_iff.symm

private theorem both_renamed (a b : Term) (U : Ultrafilter ℕ) (x : ℕ → Bool)
    (B : ℕ → ℕ) (v w z : List ℕ) :
    (support (a.query x B (w.reverse ++ v)) ∈ U ∧
      support (b.query x B (z.reverse ++ v)) ∈ U) ↔
    support (((a.pull (skip 0 z.length)).both
      (b.pull (skip z.length w.length))).query x B ((w ++ z).reverse ++ v)) ∈ U := by
  rw [← both_mem, List.reverse_append]
  have ha := Embeds.skip_slot [] z.reverse (w.reverse ++ v)
  have hb := Embeds.skip_slot z.reverse w.reverse v
  simp only [List.length_reverse, List.length_nil, List.nil_append,
    List.append_assoc] at ha hb
  rw [List.append_assoc, Term.query_pull a x B ha, Term.query_pull b x B hb]

/-- Moving number quantifiers to the front and merging all queries into one
does not require any change of the parameter or of the free variables. -/
theorem Formula.prenex (f : Formula) (U : Ultrafilter ℕ) (x : ℕ → Bool)
    (B : ℕ → ℕ) (v : List ℕ) :
    f.eval U x B v ↔ QEval f.quantifiers
      (fun w => support (f.matrix.query x B (w.reverse ++ v)) ∈ U) := by
  induction f generalizing v with
  | equal a b =>
    have he (i : ℕ) : Embeds Nat.succ v (i :: v) := fun _ => rfl
    have hc : support ((a.eqCode b).rename Nat.succ |>.query x B v) =
        { _i : ℕ | a.eval x B v = b.eval x B v } := by
      ext i
      simp [support, Term.query, Term.eval_rename _ x B (he i), Term.eval_eqCode]
    rw [eval, quantifiers, QEval, List.reverse_nil, List.nil_append, matrix, hc]
    by_cases h : a.eval x B v = b.eval x B v <;> simp [h]
    exact univ_mem
  | ask t => rfl
  | ex f ih =>
    rw [eval, quantifiers, QEval, matrix]
    apply exists_congr
    intro i
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (i :: v)
  | neg f ih =>
    rw [eval, ih, QEval.neg, quantifiers, matrix]
    apply QEval.congr
    intro w
    have hc (u : List ℕ) :
        support (f.matrix.opp.query x B u) = (support (f.matrix.query x B u))ᶜ := by
      ext i
      simp [support, Term.query, Term.eval_opp]
    rw [hc, Ultrafilter.compl_mem_iff_notMem]
  | conj f g ih jh =>
    rw [eval, ih, jh, QEval.combine, quantifiers, matrix]
    apply QEval.congr_len
    intro w hw
    rw [List.length_append] at hw
    have h := both_renamed f.matrix g.matrix U x B v
      (w.take f.quantifiers.length) (w.drop f.quantifiers.length)
    rwa [List.take_append_drop, List.length_take, List.length_drop, hw,
      Nat.add_sub_cancel_left, Nat.min_eq_left (Nat.le_add_right ..)] at h

/-- A quantifier-free matrix can be represented by a single query with
binary numerical output, uniformly in every assignment. -/
theorem Formula.one_query (f : Formula) (h : f.quantifiers = []) :
    ∃ t : Term, (∀ x B v, t.eval x B v = 0 ∨ t.eval x B v = 1) ∧
      ∀ U x B v, f.eval U x B v ↔ support (t.query x B v) ∈ U := by
  refine ⟨f.matrix.nonzero, ?_, ?_⟩
  · intro x B v
    rw [Term.eval_nonzero, Term.digit]
    split <;> simp
  · intro U x B v
    have he : f.matrix.nonzero.query x B v = f.matrix.query x B v := by
      funext i
      simp [Term.query, Term.eval_nonzero, Term.digit]
    rw [he, f.prenex, h]
    rfl

/-- Extend an assignment by a real binder and a dummy binder. -/
private def enlarge (b : Bool) (σ : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.casesOn i (if b then 1 else 0 : ℕ) fun j => σ j + 2

private theorem pad (qs : List Bool) (σ : ℕ → ℕ) (t : Term) :
    ∃ s : Term, ∀ (U : Ultrafilter ℕ) (x : ℕ → Bool) (B : ℕ → ℕ) (v w : List ℕ)
      (_h : Embeds σ v w),
      QEval qs (fun a => support (t.query x B (a.reverse ++ v)) ∈ U) ↔
      QEval (pairedPrefix qs.length) (fun a => support (s.query x B (a.reverse ++ w)) ∈ U) := by
  induction qs generalizing σ with
  | nil =>
    refine ⟨t.pull σ, ?_⟩
    intro U x B v w h
    simp only [QEval, List.reverse_nil, List.nil_append, List.length_nil,
      pairedPrefix, Term.query_pull t x B h]
  | cons b qs ih =>
    obtain ⟨s, hs⟩ := ih (enlarge b σ)
    refine ⟨s, ?_⟩
    intro U x B v w h
    cases b
    · have he (i j : ℕ) : Embeds (enlarge false σ) (i :: v) (i :: j :: w) := by
        rintro (_ | k)
        · rfl
        · exact h k
      simp only [List.length_cons, pairedPrefix, QEval, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ⟨fun ⟨i, hi⟩ j => ⟨i, (hs U x B _ _ (he i j)).mp hi⟩, fun H =>
        exists_congr (fun i => hs U x B _ _ (he i 0)) |>.mpr (H 0)⟩
    · have he (i j : ℕ) : Embeds (enlarge true σ) (i :: v) (j :: i :: w) := by
        rintro (_ | k)
        · rfl
        · exact h k
      simp only [List.length_cons, pairedPrefix, QEval, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      constructor
      · exact fun H i => ⟨0, (hs U x B _ _ (he i 0)).mp (H i)⟩
      · intro H i
        obtain ⟨j, hj⟩ := H i
        exact (hs U x B _ _ (he i j)).mpr hj

/-- The prefix starts existentially and alternates; all changes are syntactic.
The bound here is linear in the number of quantifiers, not optimized. -/
theorem Formula.sigma_normal (f : Formula) :
    ∃ s : Term, ∀ U x B v, f.eval U x B v ↔
      (quantify (false :: pairedPrefix f.quantifiers.length) (.ask s)).eval U x B v := by
  obtain ⟨s, hs⟩ := pad f.quantifiers Nat.succ f.matrix
  refine ⟨s, ?_⟩
  intro U x B v
  rw [f.prenex, quantify, eval]
  have he (i : ℕ) : Embeds Nat.succ v (i :: v) := fun _ => rfl
  have eq (i : ℕ) := (hs U x B v _ (he i)).trans
    (Formula.eval_quantify (pairedPrefix f.quantifiers.length) (.ask s) U x B (i :: v)).symm
  exact ⟨fun h => ⟨0, (eq 0).mp h⟩, fun ⟨i, hi⟩ => (eq i).mpr hi⟩

/-- Definability by a quantifier-free matrix under the specified number prefix,
with no hidden quantifiers in the matrix. -/
def AtPrefix (qs : List Bool) (U : Ultrafilter ℕ) (D : Set ℕ → Prop) : Prop :=
  ∃ (f : Formula) (B : ℕ → ℕ) (v : List ℕ), f.quantifiers = [] ∧
    ∀ x, D (support x) ↔ (Formula.quantify qs f).eval U x B v

/-- Fixed-prefix characterization. This preserves the exact prefix, in particular
the empty, Σ and Π cases. -/
theorem atPrefix_iff (qs : List Bool) (U : Ultrafilter ℕ) (D : Set ℕ → Prop) :
    AtPrefix qs U D ↔
      ∃ F : List ℕ → (ℕ → Bool) → ℕ → Bool, (∀ v, Continuous (F v)) ∧
        ∀ x, D (support x) ↔ QEval qs (fun v => support (F v x) ∈ U) := by
  constructor
  · rintro ⟨f, B, v, hf, he⟩
    obtain ⟨t, _, ht⟩ := f.one_query hf
    refine ⟨fun w x => t.query x B (w.reverse ++ v), fun _ => t.continuous_query B _, ?_⟩
    intro x
    rw [he, Formula.eval_quantify]
    exact QEval.congr qs fun _ => ht U x B _
  · rintro ⟨F, hf, he⟩
    obtain ⟨B, hB⟩ := template_represents qs F hf
    exact ⟨.ask (Term.lookup qs.length), B, [], rfl, fun x => (he x).trans (hB U x).symm⟩

theorem definable_iff_sigma (U : Ultrafilter ℕ) (D : Set ℕ → Prop) :
    Definable U D ↔ ∃ r, AtPrefix (false :: pairedPrefix r) U D := by
  constructor
  · rintro ⟨f, B, v, he⟩
    obtain ⟨t, ht⟩ := f.sigma_normal
    exact ⟨f.quantifiers.length, .ask t, B, v, rfl, fun x => (he x).trans (ht U x B v)⟩
  · rintro ⟨r, f, B, v, _, he⟩
    exact ⟨Formula.quantify (false :: pairedPrefix r) f, B, v, he⟩

end Primary

end Idempotent_Ultrafilters
