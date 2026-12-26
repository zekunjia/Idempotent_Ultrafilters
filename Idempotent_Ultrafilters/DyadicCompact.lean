module

public import Idempotent_Ultrafilters.RelCoreLocal
public import Idempotent_Ultrafilters.RelFamily
public import Idempotent_Ultrafilters.FiniteTests

/-! # Closed projections of finite constraints on three binary sequences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Dyadic

open ForcingName Rel.Profile Filter Set
open scoped Classical

variable {M : Set V} {Q : ℕ → Set ℕ → Set ℕ → Set ℕ → Prop}

/-- Closedness in the model's own Cantor space, together with a code there. -/
def Closed (M : Set V) (K : Mixed.Family) : Prop :=
  family K ∈ M ∧ K ⊆ reals M ∧ ∀ A ∈ reals M,
    (∀ n : ℕ, ∃ X ∈ K, ∀ i < n, i ∈ X ↔ i ∈ A) → A ∈ K

def projection (M : Set V) (Q : ℕ → Set ℕ → Set ℕ → Set ℕ → Prop) : Mixed.Family :=
  {X ∈ reals M | ∃ R ∈ reals M, ∃ U ∈ reals M, ∀ i, Q i X R U}

private theorem compact (hf : FiniteTest Q)
    (ok : ∀ n : ℕ, ∃ X R U, ∀ i < n, Q i X R U) :
    ∃ X R U, ∀ i, Q i X R U := by
  choose A B C h using ok
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have bits (D : ℕ → Set ℕ) :
      ∃ X : Set ℕ, ∀ i, ∀ᶠ n in p, i ∈ D n ↔ i ∈ X := by
    obtain ⟨f,hf⟩ := Selective.Tests.bit_limit p (fun n i => Decidable.decide (i ∈ D n))
    refine ⟨Selective.supp f,fun i => ?_⟩
    exact (hf i).mono fun n e => by simp only [Selective.supp,mem_ofPred_eq,← e,decide_eq_true_eq]
  obtain ⟨X,hx⟩ := bits A
  obtain ⟨R,hr⟩ := bits B
  obtain ⟨U,hu⟩ := bits C
  refine ⟨X,R,U,fun i => ?_⟩
  obtain ⟨k,f⟩ := hf i
  have tail : ∀ᶠ n in p, i < n := Ultrafilter.of_le _ (eventually_gt_atTop i)
  obtain ⟨n,hi,a⟩ := (tail.and (eventually_all.mpr fun j : Fin k =>
    (hx j.val).and ((hr j.val).and (hu j.val)))).exists
  exact (f _ _ _ _ _ _ (fun j hj => a ⟨j,hj⟩)).mp (h n i hi)

/-- When the prescribed bits belong to the model, finite feasibility
suffices for a full solution inside the model. -/
theorem solve (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : LocalTest M Q) (hf : FiniteTest Q)
    {S A : Set ℕ} (ms : S ∈ reals M) (ma : A ∈ reals M)
    (ok : ∀ n : ℕ, ∃ X R U, (∀ i < n, Q i X R U) ∧
      ∀ i < n, i ∈ S → (i ∈ X ↔ i ∈ A)) :
    ∃ X ∈ projection M Q, ∀ i ∈ S, i ∈ X ↔ i ∈ A := by
  let T (i) (X R U : Set ℕ) := Q i X R U ∧ (i ∈ S → (i ∈ X ↔ i ∈ A))
  have mt : LocalTest M T := by
    intro l n x r u ni tx tr tu
    exact (hd ni tx tr tu).and
      ((FilterTest.digit ni (Term.param (mem_reals.mp ms))).imp
        ((FilterTest.digit ni tx).iff (FilterTest.digit ni (Term.param (mem_reals.mp ma)))))
  have ft : FiniteTest T := by
    intro i
    obtain ⟨k,e⟩ := hf i
    refine ⟨max k (i+1),fun X R U B D E a => ?_⟩
    have u := e X R U B D E (fun j hj => a j (hj.trans_le (le_max_left ..)))
    simp only [T,u,(a i (Nat.lt_succ_self i |>.trans_le (le_max_right ..))).1]
  have init (n : ℕ) : ∃ X R U, ∀ i < n, T i X R U := by
    obtain ⟨X,R,U,e,o⟩ := ok n
    exact ⟨X,R,U,fun i hi => ⟨e i hi,o i hi⟩⟩
  obtain ⟨_,_,_,e⟩ := compact ft init
  obtain ⟨X,mx,R,mr,U,mu,a,_⟩ := local_approximation h hc mt ft e 0
  exact ⟨X,⟨mx,R,mr,U,mu,fun i => (a i).1⟩,fun i => (a i).2⟩

theorem projection_closed (h : TransitiveZF M) (hc : InternalChoice M)
    (hd : LocalTest M Q) (hf : FiniteTest Q) : Closed M (projection M Q) := by
  refine ⟨?_,fun _ e => e.1,fun A ma e => ?_⟩
  · refine (Rel.familyAbstraction h (fun _ : Env 0 => fun X => ∃ R ∈ reals M, ∃ U ∈ reals M, ∀ i, Q i X R U) ?_).closed Fin.elim0 (fun i => Fin.elim0 i)
    apply exReal h
    apply exReal h
    apply allNat h
    exact hd ((first M 3).num h) ((first M 0).toReal h).weaken.weaken.weaken
      ((first M 1).toReal h).weaken.weaken ((first M 2).toReal h).weaken
  · have ok (n : ℕ) : ∃ X R U, (∀ i < n, Q i X R U) ∧
        ∀ i < n, i ∈ (Set.univ : Set ℕ) → (i ∈ X ↔ i ∈ A) := by
      obtain ⟨X,⟨_,R,_,U,_,a⟩,b⟩ := e n
      exact ⟨X,R,U,fun i _ => a i,fun i hi _ => b i hi⟩
    obtain ⟨X,mx,ea⟩ := solve h hc hd hf (univ_real h) ma ok
    exact (Set.ext fun i => ea i (Set.mem_univ i)) ▸ mx

end Idempotent_Ultrafilters.Universe.Dyadic
