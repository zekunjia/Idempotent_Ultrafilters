module

public import Idempotent_Ultrafilters.ArityCompileQueries

/-!
# Common labels for the full binary space and both formal systems

The label term is the one in the two object-language proofs. Its relative
primitive recursiveness is independent of the complexity of the real
parameters. The unrestricted semantic statement imposes no condition on
the parameters and only a bit bound on the tested input.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open Modulus

variable {Γ : Ctx} {ι : Type} {p : Form (R::Γ)}

theorem VectorTerm.label_relative {t : Term (N::Γ) N} (ht : VectorTerm t)
    (γ : ι → Env Γ) {j : ι → ℕ} (P : (ι → ℕ) → Prop) (hj : P j) (hz : P (fun _ => 0))
    (hn : ∀ v : Var Γ N, P (fun a => γ a v))
    (hu : ∀ {f : ℕ → ℕ} {x : ι → ℕ}, Primrec f → P x → P (fun a => f (x a)))
    (hb : ∀ {f : ℕ → ℕ → ℕ} {x y : ι → ℕ}, Primrec₂ f → P x → P y →
      P (fun a => f (x a) (y a)))
    (hr : ∀ (v : Var Γ R) {i : ι → ℕ}, P i → P (fun a => (γ a v : ℕ → ℕ) (i a))) :
    P (fun a => (eval t.lam (γ a) : ℕ → ℕ) (j a)) := by
  obtain ⟨b,r,e,_⟩ := Arity.ordinary ht
  have d : (fun a => (eval t.lam (γ a) : ℕ → ℕ) (j a)) =
      fun a => label ⟨b,r⟩ (γ a) (j a) := funext fun a => (e _).symm
  rw [d]
  exact Modulus.label_relative _ γ P hj hz hn hu hb hr

theorem VectorTerm.label_primrec [Primcodable ι] {t : Term (N::Γ) N} (ht : VectorTerm t)
    (γ : ι → Env Γ) (hn : ∀ v : Var Γ N, Primrec (β := ℕ) (fun a => γ a v))
    (hr : ∀ v : Var Γ R, Primrec₂ (σ := ℕ) (fun a (i : ℕ) => (γ a v : ℕ → ℕ) i)) :
    Primrec₂ (σ := ℕ) (fun a (j : ℕ) => (eval t.lam (γ a) : ℕ → ℕ) j) :=
  (ht.label_relative (fun a : ι × ℕ => γ a.1) Primrec Primrec.snd (Primrec.const 0)
    (fun v => (hn v).comp Primrec.fst) (fun h h' => h.comp h')
    (fun h h' h'' => h.comp h' h'') (fun v {_} h => (hr v).comp Primrec.fst h)).to₂

namespace VectorArithmetic

def Codes (p : Form (R::Γ)) (k : ℕ) (t : Term (N::Γ) N) :=
  ∀ (γ : Env Γ) (x : ℕ → ℕ), (∀ i, x i ≤ 1) →
    (FixedTree.evaluate k (eval t.lam γ) x 0 ↔ holds p (cons (σ := R) γ x))

theorem compile_full (hp : VectorArithmetic p) :
    ∃ k : ℕ, ∃ t : Term (N::Γ) N, VectorTerm t ∧ Codes p k t ∧
      Bare [] ((TreeCode.statement p k t.lam).expand PRCode.language) := by
  obtain ⟨k,t,a,d⟩ := hp.compile
  exact ⟨k,t,a,tree_sound d,d⟩

theorem compile_presented_full (hp : VectorArithmetic p) (s : Strict.SmallCtx Γ) :
    ∃ k : ℕ, ∃ t : Term (N::Γ) N, VectorTerm t ∧ Codes p k t ∧
      Strict.Derive [] (Strict.present (TreeCode.statement p k t.lam)) ∧
      SK.Derive [] (SK.present (TreeCode.statement p k t.lam)) := by
  obtain ⟨k,t,a,d,e,_⟩ := hp.compile_presented s
  have m := (SK.conserves ((TreeCode.statement p k t.lam).expand_unindexed PRCode.language)).mp e
  exact ⟨k,t,a,tree_sound m,d,e⟩

theorem primrec_code_full {q : Form [R]} (hp : VectorArithmetic q) :
    ∃ k : ℕ, ∃ c : ℕ → ℕ, Primrec c ∧
      ∀ x : ℕ → ℕ, (∀ i, x i ≤ 1) →
        (FixedTree.evaluate k c x 0 ↔ holds q (cons (σ := R) empty x)) := by
  obtain ⟨k,t,r,a,_⟩ := hp.compile_full
  have h := r.label_primrec (fun _ : Unit => empty) (fun v => nomatch v) (fun v => nomatch v)
  exact ⟨k,eval t.lam empty,h.comp (Primrec.const ()) Primrec.id,a empty⟩

end VectorArithmetic

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
