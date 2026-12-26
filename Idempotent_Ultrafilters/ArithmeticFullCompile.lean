module

public import Idempotent_Ultrafilters.ArithmeticFullTree

/-! # Uniform fixed-height codes for the full binary space -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx} {ι : Type} {p : Form (R::Γ)}

namespace Modulus

/-- A numerical address and the current parameters suffice to compute a
label. There is no argument slot for the input being tested. -/
def label (t : Code (N::Γ)) (γ : Env Γ) (j : ℕ) : ℕ := value t (cons (σ := N) γ j)

def Codes (p : Form (R::Γ)) (k : ℕ) (t : Code (N::Γ)) : Prop :=
  ∀ (γ : Env Γ) (x : ℕ → ℕ), (∀ i, x i ≤ 1) →
    (FixedTree.evaluate k (label t γ) x 0 ↔ holds p (cons (σ := R) γ x))

/-- The label is primitive recursive relative to the parameters in
the closure sense: it belongs to every class containing the inputs
and closed under primitive operations and calls to the parameter reals. -/
theorem label_relative (t : Code (N::Γ)) (γ : ι → Env Γ) {j : ι → ℕ}
    (P : (ι → ℕ) → Prop) (hj : P j) (hz : P (fun _ => 0))
    (hn : ∀ v : Var Γ N, P (fun a => γ a v))
    (hu : ∀ {f : ℕ → ℕ} {x : ι → ℕ}, Primrec f → P x → P (fun a => f (x a)))
    (hb : ∀ {f : ℕ → ℕ → ℕ} {x y : ι → ℕ}, Primrec₂ f → P x → P y →
      P (fun a => f (x a) (y a)))
    (hr : ∀ (v : Var Γ R) {i : ι → ℕ}, P i → P (fun a => (γ a v : ℕ → ℕ) (i a))) :
    P (fun a => label t (γ a) (j a)) := by
  refine value_relative t (fun a => cons (σ := N) (γ a) (j a)) P hz ?_ hu hb ?_
  · intro v
    cases v with
    | zero => exact hj
    | succ v => exact hn v
  · intro v i h
    cases v with
    | succ v => exact hr v h

theorem label_primrec [Primcodable ι] (t : Code (N::Γ)) (γ : ι → Env Γ)
    (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => γ a v))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => (γ a v : ℕ → ℕ) i)) :
    Primrec₂ (fun a j => label t (γ a) j) :=
  (label_relative t (fun a : ι × ℕ => γ a.1) Primrec Primrec.snd (Primrec.const 0)
    (fun v => (hn v).comp Primrec.fst) (fun h h' => h.comp h')
    (fun h h' h'' => h.comp h' h'') (fun v {_} h => (hr v).comp Primrec.fst h)).to₂

end Modulus

open Modulus

/-- One code term and height work for all full environments, with the
same object-language equivalence in the recursion-only calculus. -/
theorem Arithmetic.compile_full (hp : Arithmetic p) :
    ∃ k : ℕ, ∃ t : Code (N::Γ), Codes p k t ∧
      Bare [] ((TreeCode.statement p k t.val.lam).expand PRCode.language) := by
  obtain ⟨k,t,a,d⟩ := hp.compile
  exact ⟨k,⟨t,a⟩,tree_sound d,d⟩

/-- The two syntactic proofs and the unrestricted semantic statement
refer to exactly the same height and label. -/
theorem Arithmetic.compile_presented_full (hp : Arithmetic p) (s : Strict.SmallCtx Γ) :
    ∃ k : ℕ, ∃ t : Code (N::Γ), Codes p k t ∧
      Strict.Derive [] (Strict.present (TreeCode.statement p k t.val.lam)) ∧
      SK.Derive [] (SK.present (TreeCode.statement p k t.val.lam)) := by
  obtain ⟨k,t,a,d,e⟩ := hp.compile_presented s
  have m := (SK.conserves ((TreeCode.statement p k t.lam).expand_unindexed PRCode.language)).mp e
  exact ⟨k,⟨t,a⟩,tree_sound m,d,e⟩

theorem Arithmetic.primrec_code_full {q : Form [R]} (hp : Arithmetic q) :
    ∃ k : ℕ, ∃ c : ℕ → ℕ, Primrec c ∧
      ∀ x : ℕ → ℕ, (∀ i, x i ≤ 1) →
        (FixedTree.evaluate k c x 0 ↔ holds q (cons (σ := R) empty x)) := by
  obtain ⟨k,t,a,_⟩ := hp.compile_full
  have h := label_primrec t (fun _ : Unit => empty) (fun v => nomatch v) (fun v => nomatch v)
  exact ⟨k,label t empty,h.comp (Primrec.const ()) Primrec.id,a empty⟩

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
