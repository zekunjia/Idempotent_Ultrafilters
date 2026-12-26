module

public import Idempotent_Ultrafilters.LambdaCompileNumbers

/-! # Building uniform finite trees by countable union and intersection -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode

open PRCode.Vocabulary
noncomputable section

open scoped Classical

variable {Γ Δ : Ctx}

theorem Scalar.ite {f g h : NumFn Γ} (x : Scalar Γ f) (y : Scalar Γ g)
    (z : Scalar Γ h) :
    Scalar Γ fun C a => if f C a = C.zero then g C a else h C a := by
  refine ((y.binary Primrec₂.natPair z).binary Search.pickPrim x).congr fun C v => ?_
  rw [(labels.implements C).as_pick labels_tree.toCore,(labels.implements C).as_pair labels_tree.toCore]
  split
  · next d => rw [d]; exact C.programs_arithmetic.pick_left _ _
  · next d => exact C.programs_arithmetic.pick_right _ _ d

def Code (Γ : Ctx) (k : ℕ) (P : Test Γ) : Prop :=
  ∃ c : NumFn (N::Γ), Scalar (N::Γ) c ∧
    ∀ C : Chain .recursion, ∀ a : Args C Γ, ∀ X : Elem C R, C.labelsFrame.Bits X →
      (Eval C X (fun i => c C (a,i)) k C.zero ↔ P C a X)

namespace Code

variable {k l : ℕ} {P Q : Test Γ}

theorem congr (p : Code Γ k P)
    (e : ∀ C a X, C.labelsFrame.Bits X → (P C a X ↔ Q C a X)) : Code Γ k Q := by
  obtain ⟨c,d,h⟩ := p
  exact ⟨c,d,fun C a X b => (h C a X b).trans (e C a X b)⟩

theorem pre (p : Code Γ k P) {s : (C : Chain .recursion) → Args C Δ → Args C Γ} (d : Pull Γ Δ s) :
    Code Δ k fun C a X => P C (s C a) X := by
  obtain ⟨t,e,h⟩ := p
  exact ⟨_,e.pre (d.wk.cons Scalar.last),fun C a X b => h C (s C a) X b⟩

theorem branch {D : Test (N::Γ)} (p : Code (N::Γ) k D)
    {b : NumFn Γ} (hb : Scalar Γ b) : Code Γ (k+1) fun C a X =>
      (b C a = C.zero ∧ ∃ i, D C (a,i) X) ∨
      (b C a ≠ C.zero ∧ ∀ i, D C (a,i) X) := by
  obtain ⟨t,h,d⟩ := p
  have s : Scalar (N::Γ) fun C v => if v.2 = C.zero then b C v.1 else
      t C ((v.1,first C v.2),rest C v.2) :=
    Scalar.last.ite hb.wk (h.pre ((drop_pull.cons
      (Scalar.last.unary head_pr)).cons (Scalar.last.unary tail_pr)))
  refine ⟨_,s,fun C a X hx => ?_⟩
  let c := fun z => if z = C.zero then b C a else t C ((a,first C z),rest C z)
  have child (i : C.Num) : Eval C X c k (step C C.zero i) ↔ D C (a,i) X := by
    apply Iff.trans _ (d C (a,i) X hx)
    apply subtree_root
    intro z hz hi
    simp only [c,ite_eq_right hz,hi]
  change Eval C X c (k+1) C.zero ↔ _
  rw [Eval,show c C.zero = b C a by simp [c]]
  exact or_congr (and_congr Iff.rfl (exists_congr child))
    (and_congr Iff.rfl (forall_congr' child))

theorem ex {D : Test (N::Γ)} (p : Code (N::Γ) k D) :
    Code Γ (k+1) fun C a X => ∃ i, D C (a,i) X :=
  (p.branch Scalar.zero).congr (fun _ _ _ _ => by simp)

theorem all {D : Test (N::Γ)} (p : Code (N::Γ) k D) :
    Code Γ (k+1) fun C a X => ∀ i, D C (a,i) X :=
  (p.branch Scalar.zero.succ).congr (fun C _ _ _ => by simp [C.succ_ne_zero])

theorem pad (p : Code Γ k P) (h : k ≤ l) : Code Γ l P := by
  induction h with
  | refl => exact p
  | step _ ih =>
    exact (ih.pre (drop_pull (σ := N))).ex.congr (fun C _ _ _ =>
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨C.zero,h⟩⟩)

theorem cases (p : Code Γ k P) (q : Code Γ k Q) :
    Code (N::Γ) k fun C a X => if a.2 = C.zero then P C a.1 X else Q C a.1 X := by
  obtain ⟨t,d,h⟩ := p.pre (drop_pull (σ := N))
  obtain ⟨u,e,g⟩ := q.pre (drop_pull (σ := N))
  refine ⟨_,Scalar.last.wk.ite d e,fun C a X hx => ?_⟩
  by_cases b : a.2 = C.zero
  · simp only [ite_eq_left b]
    exact h C a X hx
  · simp only [ite_eq_right b]
    exact g C a X hx

theorem conj (p : Code Γ k P) (q : Code Γ l Q) :
    Code Γ (max k l + 1) fun C a X => P C a X ∧ Q C a X := by
  refine ((p.pad (le_max_left k l)).cases (q.pad (le_max_right k l))).all.congr ?_
  intro C a X _
  constructor
  · intro h
    exact ⟨by simpa using h C.zero,by simpa [C.succ_ne_zero] using h (C.succ C.zero)⟩
  · rintro ⟨u,v⟩ i
    split <;> assumption

theorem disj (p : Code Γ k P) (q : Code Γ l Q) :
    Code Γ (max k l + 1) fun C a X => P C a X ∨ Q C a X := by
  refine ((p.pad (le_max_left k l)).cases (q.pad (le_max_right k l))).ex.congr ?_
  intro C a X _
  constructor
  · rintro ⟨i,h⟩
    split at h
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨C.zero,by simpa⟩
    · exact ⟨C.succ C.zero,by simpa [C.succ_ne_zero]⟩

end Code

end
end Idempotent_Ultrafilters.Higher.Lambda.Henkin.TreeCode
