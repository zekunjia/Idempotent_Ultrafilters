module

public import Idempotent_Ultrafilters.PrimaryGraphLogic

/-!
# Ordinary arithmetic graphs of numerical terms

The finite trace in a primitive recursion is represented by two numbers.
The two infinite input streams are parameters of the formula, not part of
the trace.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary.Graph

open Constructible (Ctx T)

/-- A run of length `n` can be certified by a pair of numbers. -/
theorem run_iff (base : ℕ) (step : ℕ → ℕ → ℕ) (n z : ℕ) :
    Nat.rec (motive := fun _ => ℕ) base step n = z ↔
    ∃ a b : ℕ, (∃ u, base = u ∧ entry a b 0 = u) ∧
      (∀ i, i < n → ∃ u v, entry a b i = u ∧ entry a b (i+1) = v ∧ step i u = v) ∧
      entry a b n = z := by
  let f := Nat.rec (motive := fun _ => ℕ) base step
  constructor
  · intro eqn
    let l := List.ofFn (fun i : Fin (n+1) => f i)
    let p := (Nat.unbeta l).unpair
    have e (i : ℕ) (hi : i ≤ n) : entry p.1 p.2 i = f i := by
      have h : i < l.length := by simp [l,hi]
      change Nat.beta (Nat.unbeta l) i = f i
      rw [Nat.beta_unbeta_coe l ⟨i,h⟩]
      change l[i] = f i
      simp only [l,List.getElem_ofFn]
    exact ⟨p.1,p.2,⟨base,rfl,e 0 (Nat.zero_le _)⟩,
      fun i hi => ⟨f i,f (i+1),e i hi.le,e (i+1) hi,rfl⟩,(e n le_rfl).trans eqn⟩
  · rintro ⟨a,b,⟨u,rfl,he⟩,hs,ht⟩
    have e (i : ℕ) (h : i ≤ n) : f i = entry a b i := by
      induction i with
      | zero => exact he.symm
      | succ i ih =>
        obtain ⟨u,v,hu,hv,q⟩ := hs i h
        change step i (f i) = _
        rwa [ih (Nat.le_of_succ_le h),hu,hv]
    exact (e n le_rfl).trans ht

variable {A : Type} {c : Ctx A} {X B : A → ℕ → ℕ} {l : A → List ℕ}
  {x z : A → ℕ}

def Vars (c : Ctx A) (l : A → List ℕ) := ∀ i, T c (fun a => (l a).getD i 0)

theorem Vars.num (h : Vars c l) : Vars (c.num ℕ) (fun a => l a.1) :=
  fun i => (h i).num

theorem Vars.cons (h : Vars c l) (e : T c x) : Vars c fun a => x a :: l a := by
  rintro (_|i)
  · exact e
  · exact h i

theorem test (t : Term) (hx : Read c X) (hb : Read c B) (v : Vars c l) (w : T c z) :
    D c fun a => t.baire (X a) (B a) (l a) = z a := by
  induction t generalizing A with
  | zero => exact D.eq (T.const 0) w
  | arg i => exact D.eq (v i) w
  | succ t ih =>
    have h : D c fun a => ∃ i, t.baire (X a) (B a) (l a) = i ∧ i+1 = z a := by
      apply D.ex
      exact (ih hx.num hb.num v.num T.var).conj (D.eq (T.var.add (T.const 1)) w.num)
    exact h.congr fun _ => by simp [Term.baire]
  | input t ih =>
    have h : D c fun a => ∃ i, t.baire (X a) (B a) (l a) = i ∧ X a i = z a := by
      apply D.ex
      exact (ih hx.num hb.num v.num T.var).conj (hx.num.test T.var w.num)
    exact h.congr fun _ => by simp [Term.baire]
  | param t ih =>
    have h : D c fun a => ∃ i, t.baire (X a) (B a) (l a) = i ∧ B a i = z a := by
      apply D.ex
      exact (ih hx.num hb.num v.num T.var).conj (hb.num.test T.var w.num)
    exact h.congr fun _ => by simp [Term.baire]
  | pair t u ih jh =>
    have h : D c fun a => ∃ i j, t.baire (X a) (B a) (l a) = i ∧
        u.baire (X a) (B a) (l a) = j ∧ Nat.pair i j = z a := by
      apply D.ex
      apply D.ex
      exact (ih hx.num.num hb.num.num v.num.num T.var.num).conj
        ((jh hx.num.num hb.num.num v.num.num T.var).conj (D.pair T.var.num T.var w.num.num))
    exact h.congr fun _ => by simp [Term.baire]
  | iter t u s ih jh kh =>
    simp only [Term.baire,run_iff]
    have h : D c fun a => ∃ n, s.baire (X a) (B a) (l a) = n ∧ ∃ b d : ℕ,
        (∃ y, t.baire (X a) (B a) (l a) = y ∧ entry b d 0 = y) ∧
        (∀ i, i < n → ∃ y z, entry b d i = y ∧ entry b d (i+1) = z ∧
          u.baire (X a) (B a) (i :: y :: l a) = z) ∧ entry b d n = z a := by
      apply D.ex
      apply (kh hx.num hb.num v.num T.var).conj
      apply D.ex
      apply D.ex
      refine D.conj ?_ (D.conj ?_ (D.entry T.var.num T.var T.var.num.num w.num.num.num))
      · apply D.ex
        exact (ih hx.num.num.num.num hb.num.num.num.num v.num.num.num.num T.var).conj
          (D.entry T.var.num.num T.var.num (T.const 0) T.var)
      · apply D.all
        apply (D.lt T.var T.var.num.num.num).imp
        apply D.ex
        apply D.ex
        refine (D.entry T.var.num.num.num.num T.var.num.num.num T.var.num.num T.var.num).conj
          ((D.entry T.var.num.num.num.num T.var.num.num.num
            (T.var.num.num.add (T.const 1)) T.var).conj ?_)
        exact jh hx.num.num.num.num.num.num hb.num.num.num.num.num.num
          ((v.num.num.num.num.num.num.cons T.var.num).cons T.var.num.num) T.var
    exact h.congr fun _ => by simp

end Idempotent_Ultrafilters.Primary.Graph
