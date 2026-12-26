module

public import Idempotent_Ultrafilters.LambdaCompileAtoms

/-! # Uniform codes of the two polarities of an arithmetic test -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

def Both (Γ : Ctx) (P : Test Γ) : Prop :=
  ∃ k, Code Γ k P ∧ Code Γ k fun C a X => ¬ P C a X

namespace Both

variable {Γ : Ctx} {P Q : Test Γ} {f g : NumFn Γ}

theorem congr (p : Both Γ P) (e : ∀ C v X, P C v X ↔ Q C v X) : Both Γ Q := by
  obtain ⟨k,t,u⟩ := p
  exact ⟨k,t.congr (fun C v X _ => e C v X),u.congr (fun C v X _ => not_congr (e C v X))⟩

theorem atom (a : Scalar Γ f) : Both Γ fun C v _ => f C v = C.zero := by
  obtain ⟨_,t,e⟩ := a.bar
  exact ⟨0,Code.atom a,(Code.atom t).congr (fun C v _ _ => e C v)⟩

theorem eq (a : Scalar Γ f) (b : Scalar Γ g) :
    Both Γ fun C v _ => f C v = g C v := by
  obtain ⟨_,t,e⟩ := a.eq b
  exact (atom t).congr (fun C v _ => e C v)

theorem read (a : Scalar Γ f) (b : Scalar Γ g) :
    Both Γ fun C v X => apply C X (f C v) = g C v := by
  obtain ⟨_,t,e⟩ := (Scalar.last.binary Word.bit_pr a.wk).eq b.wk
  obtain ⟨_,s,d⟩ := t.bar
  exact ⟨1,Code.atBit a t (fun C v x => x = g C v) (fun C v j => e C (v,j)),
    Code.atBit a s (fun C v x => x ≠ g C v)
      (fun C v j => (d C (v,j)).trans (not_congr (e C (v,j))))⟩

theorem neg (p : Both Γ P) : Both Γ fun C v X => ¬ P C v X := by
  obtain ⟨k,t,u⟩ := p
  exact ⟨k,u,t.congr (fun _ _ _ _ => not_not.symm)⟩

theorem conj (p : Both Γ P) (q : Both Γ Q) :
    Both Γ fun C v X => P C v X ∧ Q C v X := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,c,d⟩ := q
  exact ⟨_,a.conj c,(b.disj d).congr (fun _ _ _ _ => by tauto)⟩

theorem imp (p : Both Γ P) (q : Both Γ Q) :
    Both Γ fun C v X => P C v X → Q C v X :=
  (p.conj q.neg).neg.congr (fun _ _ _ => by tauto)

theorem ex {P : Test (N::Γ)} (p : Both (N::Γ) P) :
    Both Γ fun C v X => ∃ i, P C (v,i) X := by
  obtain ⟨_,a,b⟩ := p
  exact ⟨_,a.ex,b.all.congr (fun _ _ _ _ => not_exists.symm)⟩

theorem all {P : Test (N::Γ)} (p : Both (N::Γ) P) :
    Both Γ fun C v X => ∀ i, P C (v,i) X :=
  p.neg.ex.neg.congr (fun _ _ _ => by simp)

end Both

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
