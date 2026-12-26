module

public import Idempotent_Ultrafilters.FragmentPairs

/-! # The absolute natural numbers in finite fragments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Set Filter

variable {M N : Set V}

variable {n : ℕ} {f g : Env n → V}

theorem Expr.empty : Expr fun _ : Env n => (∅ : V) := by
  apply of_membership (fun _ h _ _ => h.empty)
  · exact ((top n).eq (top n)).neg.congr fun _ _ _ => by simp
  · exact Eventually.of_forall fun _ _ _ _ hz => (ZFSet.notMem_empty _ hz).elim

theorem Expr.insert (a : Expr f) (b : Expr g) :
    Expr fun v => Insert.insert (f v) (g v) := by
  apply of_membership
  · exact fun _ h v hv => insert_mem h (at_zf a.closed h v hv) (at_zf b.closed h v hv)
  · exact (((top n).eq a.weaken).or ((top n).mem b.weaken)).congr
      fun _ _ _ => ZFSet.mem_insert_iff.symm
  · filter_upwards [down,a.closed,b.closed] with M d u w v hv x hx
    rcases ZFSet.mem_insert_iff.mp hx with rfl|hx
    · exact u v hv
    · exact d (w v hv) hx

theorem Expr.succ (a : Expr f) : Expr fun v => Insert.insert (f v) (f v) := a.insert a

theorem Expr.nat (i : ℕ) : Expr fun _ : Env n => Universe.nat i := by
  induction i with
  | zero => exact empty
  | succ i ih => exact ih.succ

def NaturalDomain (W : V) := (∅ : V) ∈ W ∧
  (∀ x ∈ W, insert x x ∈ W) ∧ ∀ x ∈ W, x = ∅ ∨ ∃ y ∈ W, x = insert y y

theorem natural_iff (W : V) : NaturalDomain W ↔ W = ZFSet.omega := by
  constructor
  · rintro ⟨z,s,p⟩
    ext x
    rw [mem_omega]
    constructor
    · induction x using ZFSet.mem_wf.induction with
      | h x ih =>
        intro hx
        rcases p x hx with rfl|⟨y,hy,rfl⟩
        · exact ⟨0,rfl⟩
        obtain ⟨i,rfl⟩ := ih y (ZFSet.mem_insert _ _) hy
        exact ⟨i+1,rfl⟩
    · rintro ⟨i,rfl⟩
      induction i with
      | zero => exact z
      | succ i ih => exact s _ ih
  · rintro rfl
    refine ⟨ZFSet.omega_zero,fun x hx => ?_,fun x hx => ?_⟩
    · obtain ⟨i,rfl⟩ := mem_omega.mp hx
      exact nat_mem_omega (i+1)
    · obtain ⟨i,rfl⟩ := mem_omega.mp hx
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨_,nat_mem_omega i,rfl⟩

theorem Expr.omega : Expr fun _ : Env n => (ZFSet.omega : V) := by
  apply of_graph _ (fun _ h _ _ => h.infinity)
  have a : Test fun _ (v : Env (n+1)) => NaturalDomain (v 0) := by
    unfold NaturalDomain
    apply (empty.mem (top n)).and
    apply Test.and
    · apply ball (top n)
      exact (top (n+1)).succ.mem (top n).weaken
    · apply ball (top n)
      apply ((top (n+1)).eq empty).or
      apply bex (top n).weaken
      exact (top (n+1)).weaken.eq (top (n+2)).succ
  exact a.congr fun _ _ _ => natural_iff _

theorem Expr.num (a : Expr f) : Expr fun v => Universe.nat (Universe.num (f v)) := by
  apply of_graph _ (fun _ h _ _ => nat_mem_model h _)
  have w := a.weaken.mem omega
  apply ((w.and ((top n).eq a.weaken)).or (w.neg.and ((top n).eq empty))).congr
  intro _ v _
  by_cases e : f (drop v) ∈ ZFSet.omega
  · rw [nat_num e]
    simp [e]
  · simp [Universe.num,e,nat_zero]

theorem exNat (P : Set V → Env n → ℕ → Prop)
    (t : Test fun M (v : Env (n+1)) => P M (drop v) (num (v 0))) :
    Test fun M v => ∃ i, P M v i := by
  apply (bex Expr.omega (fun M v x => P M v (num x)) t).congr
  intro M v _
  exact ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩,fun ⟨i,h⟩ => ⟨_,nat_mem_omega i,by simpa only [num_nat]⟩⟩

theorem allNat (P : Set V → Env n → ℕ → Prop)
    (t : Test fun M (v : Env (n+1)) => P M (drop v) (num (v 0))) :
    Test fun M v => ∀ i, P M v i :=
  (exNat (fun M v i => ¬ P M v i) t.neg).neg.congr fun _ _ _ => by simp

end Idempotent_Ultrafilters.Universe.Fragment
