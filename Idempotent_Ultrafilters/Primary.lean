module

public import Idempotent_Ultrafilters.Table

/-!
# Arithmetic formulas with non-nested ultrafilter tests

Numerical terms cannot call the ultrafilter. Formulas can test a set
defined by a term and can use negation, conjunction and number quantification.
Every formula is equivalent, simultaneously for all ultrafilters and inputs,
to a fixed number prefix followed by a single table-lookup test. Conversely
every continuous array under a finite prefix admits such a formula.
-/

@[expose] public section

open Filter

namespace Idempotent_Ultrafilters

theorem QEval.congr_len (qs : List Bool) {P Q : List ℕ → Prop}
    (h : ∀ v : List ℕ, v.length = qs.length → (P v ↔ Q v)) :
    QEval qs P ↔ QEval qs Q := by
  induction qs generalizing P Q with
  | nil => exact h [] rfl
  | cons b qs ih =>
    cases b
    · rw [QEval, QEval]
      exact exists_congr fun i => ih fun v hv => h (i :: v) (by simp [hv])
    · rw [QEval, QEval]
      exact forall_congr' fun i => ih fun v hv => h (i :: v) (by simp [hv])

theorem QEval.append (qs rs : List Bool) (P : List ℕ → Prop) :
    QEval (qs ++ rs) P ↔ QEval qs (fun v => QEval rs (fun w => P (v ++ w))) := by
  induction qs generalizing P with
  | nil => simp [QEval]
  | cons b qs ih =>
    cases b <;> simp only [List.cons_append, QEval, ih]

theorem QEval.neg (qs : List Bool) (P : List ℕ → Prop) :
    (¬ QEval qs P) ↔ QEval (qs.map Bool.not) (fun v => ¬ P v) := by
  induction qs generalizing P with
  | nil => rfl
  | cons b qs ih =>
    cases b <;> simp only [QEval, List.map_cons, Bool.not_true, Bool.not_false,
      not_exists, not_forall, ih]

theorem QEval.and_right (qs : List Bool) (P : List ℕ → Prop) (A : Prop) :
    (QEval qs P ∧ A) ↔ QEval qs (fun v => P v ∧ A) := by
  induction qs generalizing P with
  | nil => rfl
  | cons b qs ih =>
    cases b <;> simp only [QEval, ← ih, forall_and, exists_and_right, forall_const]

theorem QEval.and_left (qs : List Bool) (P : List ℕ → Prop) (A : Prop) :
    (A ∧ QEval qs P) ↔ QEval qs (fun v => A ∧ P v) := by
  rw [and_comm, QEval.and_right]
  exact QEval.congr _ fun _ => and_comm

theorem QEval.combine (qs rs : List Bool) (P Q : List ℕ → Prop) :
    (QEval qs P ∧ QEval rs Q) ↔
    QEval (qs ++ rs) (fun v => P (v.take qs.length) ∧ Q (v.drop qs.length)) := by
  rw [QEval.and_right, QEval.append]
  apply QEval.congr_len
  intro v hv
  rw [QEval.and_left]
  apply QEval.congr
  intro w
  rw [← hv, List.take_left, List.drop_left]

namespace Primary

/-- Equality and non-nested queries, closed under a complete collection of
Boolean connectives and number quantifiers. -/
inductive Formula where
  | equal (a b : Term)
  | ask (t : Term)
  | neg (f : Formula)
  | conj (f g : Formula)
  | ex (f : Formula)

def Formula.eval : Formula → Ultrafilter ℕ → (ℕ → Bool) → (ℕ → ℕ) → List ℕ → Prop
  | .equal a b, _, x, B, v => a.eval x B v = b.eval x B v
  | .ask t, U, x, B, v => support (t.query x B v) ∈ U
  | .neg f, U, x, B, v => ¬ f.eval U x B v
  | .conj f g, U, x, B, v => f.eval U x B v ∧ g.eval U x B v
  | .ex f, U, x, B, v => ∃ i, f.eval U x B (i :: v)

def Formula.disj (f g : Formula) := (f.neg.conj g.neg).neg

def Formula.all (f : Formula) := f.neg.ex.neg

def Formula.quantify : List Bool → Formula → Formula
  | [], f => f
  | true :: qs, f => (quantify qs f).all
  | false :: qs, f => (quantify qs f).ex

theorem Formula.eval_quantify (qs : List Bool) (f : Formula)
    (U : Ultrafilter ℕ) (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    (quantify qs f).eval U x B v ↔ QEval qs (fun w => f.eval U x B (w.reverse ++ v)) := by
  induction qs generalizing v with
  | nil => rfl
  | cons b qs ih =>
    cases b <;> simp only [quantify, QEval, all, eval, not_exists, not_not, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-- A numerical prefix and continuous array before specializing the ultrafilter. -/
def Represents (qs : List Bool) (D : Ultrafilter ℕ → (ℕ → Bool) → Prop) : Prop :=
  ∃ F : List ℕ → (ℕ → Bool) → ℕ → Bool, (∀ v, Continuous (F v)) ∧
    ∀ U x, D U x ↔ QEval qs (fun v => support (F v x) ∈ U)

theorem Represents.neg {qs : List Bool} {D : Ultrafilter ℕ → (ℕ → Bool) → Prop}
    (h : Represents qs D) : Represents (qs.map Bool.not) (fun U x => ¬ D U x) := by
  obtain ⟨F, hf, he⟩ := h
  refine ⟨fun v x n => !(F v x n), ?_, ?_⟩
  · intro v
    exact continuous_pi fun n => (continuous_of_discreteTopology (f := Bool.not)).comp
      (continuous_pi_iff.mp (hf v) n)
  · intro U x
    dsimp only
    rw [he, QEval.neg]
    apply QEval.congr
    intro v
    have hc : support (fun n => !(F v x n)) = (support (F v x))ᶜ := by
      ext i
      simp [support]
    rw [hc, Ultrafilter.compl_mem_iff_notMem]

theorem Represents.conj {qs rs : List Bool} {D E : Ultrafilter ℕ → (ℕ → Bool) → Prop}
    (h : Represents qs D) (k : Represents rs E) :
    Represents (qs ++ rs) (fun U x => D U x ∧ E U x) := by
  obtain ⟨F, hf, he⟩ := h
  obtain ⟨G, hg, hk⟩ := k
  refine ⟨fun v x n => F (v.take qs.length) x n && G (v.drop qs.length) x n, ?_, ?_⟩
  · intro v
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
      ((continuous_pi_iff.mp (hf _) n).prodMk (continuous_pi_iff.mp (hg _) n))
  · intro U x
    dsimp only
    rw [he, hk, QEval.combine]
    apply QEval.congr
    intro v
    have hc (a b : ℕ → Bool) : support (fun n => a n && b n) = support a ∩ support b := by
      ext i
      simp [support]
    rw [hc]
    exact inter_mem_iff.symm

theorem Represents.ex {qs : List Bool} {D : ℕ → Ultrafilter ℕ → (ℕ → Bool) → Prop}
    (h : ∀ i, Represents qs (D i)) : Represents (false :: qs) (fun U x => ∃ i, D i U x) := by
  choose F hf he using h
  exact ⟨fun v => F (v.headD 0) v.tail, fun _ => hf _ _,
    fun U x => exists_congr fun i => he i U x⟩

def Formula.quantifiers : Formula → List Bool
  | .equal _ _ | .ask _ => []
  | .neg f => f.quantifiers.map Bool.not
  | .conj f g => f.quantifiers ++ g.quantifiers
  | .ex f => false :: f.quantifiers

theorem Formula.normalize (f : Formula) (B : ℕ → ℕ) (v : List ℕ) :
    Represents f.quantifiers (fun U x => f.eval U x B v) := by
  induction f generalizing v with
  | equal a b =>
    refine ⟨fun _ x _ => decide (a.eval x B v = b.eval x B v), ?_, ?_⟩
    · intro _
      apply continuous_pi
      intro _
      exact (continuous_of_discreteTopology (f := fun p : ℕ × ℕ => decide (p.1 = p.2))).comp
        ((a.continuous_eval B v).prodMk (b.continuous_eval B v))
    · intro U x
      by_cases h : a.eval x B v = b.eval x B v <;>
        simp [support, eval, quantifiers, QEval, h]
      exact Filter.univ_mem
  | ask t =>
    exact ⟨fun _ x => t.query x B v, fun _ => t.continuous_query B v, fun _ _ => Iff.rfl⟩
  | neg f ih => exact (ih v).neg
  | conj f g ih jh => exact (ih v).conj (jh v)
  | ex f ih =>
    exact Represents.ex (D := fun i U x => f.eval U x B (i :: v)) fun i => ih (i :: v)

/-- One fixed single-query formula for each quantifier prefix. -/
def template (qs : List Bool) : Formula := Formula.quantify qs (.ask (Term.lookup qs.length))

theorem template_represents (qs : List Bool) (F : List ℕ → (ℕ → Bool) → ℕ → Bool)
    (hf : ∀ v, Continuous (F v)) :
    ∃ B : ℕ → ℕ, ∀ U x, (template qs).eval U x B [] ↔
      QEval qs (fun v => support (F v x) ∈ U) := by
  obtain ⟨B, hB⟩ := Term.code_array (fun v => F v.reverse) (fun v => hf v.reverse)
  refine ⟨B, ?_⟩
  intro U x
  rw [template, Formula.eval_quantify]
  apply QEval.congr_len
  intro v hv
  have he := hB v.reverse x
  simp only [List.length_reverse, hv, List.reverse_reverse] at he
  rw [List.append_nil, Formula.eval, he]

/-- Normalization works for all inputs and ultrafilters *at once*. The new
numerical parameter may depend on the initial parameter and free variables,
but the template depends only on the quantifiers of the syntax. -/
theorem Formula.uniform (f : Formula) (B : ℕ → ℕ) (v : List ℕ) :
    ∃ C : ℕ → ℕ, ∀ U x, f.eval U x B v ↔ (template f.quantifiers).eval U x C [] := by
  obtain ⟨F, hf, he⟩ := f.normalize B v
  obtain ⟨C, hc⟩ := template_represents f.quantifiers F hf
  exact ⟨C, fun U x => (he U x).trans (hc U x).symm⟩

def Definable (U : Ultrafilter ℕ) (D : Set ℕ → Prop) : Prop :=
  ∃ (f : Formula) (B : ℕ → ℕ) (v : List ℕ), ∀ x, D (support x) ↔ f.eval U x B v

theorem arith_iff_primary {U : Ultrafilter ℕ} {D : Set ℕ → Prop} :
    ArithReducible U D ↔ Definable U D := by
  constructor
  · rintro ⟨qs, F, hf, he⟩
    obtain ⟨B, hB⟩ := template_represents qs F hf
    exact ⟨template qs, B, [], fun x => (he x).trans (hB U x).symm⟩
  · rintro ⟨f, B, v, h⟩
    obtain ⟨F, hf, he⟩ := f.normalize B v
    exact ⟨f.quantifiers, F, hf, fun x => (h x).trans (he U x)⟩

theorem primary_iff_red {U : Ultrafilter ℕ} {D : Set ℕ → Prop} :
    Definable U D ↔ ∃ r, Red U r D := arith_iff_primary.symm.trans arith_iff_red

end Primary

theorem AvoidsIdempotents.not_primary {U q : Ultrafilter ℕ} (h : AvoidsIdempotents U)
    (hf : Free q) (hi : Idempotent q) : ¬ Primary.Definable U (fun x => x ∈ q) :=
  fun hd => h.not_arith hf hi (Primary.arith_iff_primary.mpr hd)

theorem AvoidsProducts.not_primary {U V W : Ultrafilter ℕ} (h : AvoidsProducts U)
    (hv : Free V) (hw : Free W) : ¬ Primary.Definable U (fun x => x ∈ tensor V W) := by
  intro hd
  obtain ⟨r, hr⟩ := Primary.primary_iff_red.mp hd
  exact h V W hv hw r hr

end Idempotent_Ultrafilters
