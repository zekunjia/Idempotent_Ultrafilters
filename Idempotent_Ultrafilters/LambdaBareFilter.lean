module

public import Idempotent_Ultrafilters.LambdaCoreFree
public import Idempotent_Ultrafilters.LambdaBareCases
public import Idempotent_Ultrafilters.LambdaCoreBooleans

/-!
# Complementation on tails in a recursion-only deciding chain

A tail is parameterized by the sums of the successor of a fixed bound
with all internal numbers. Both the bound and the summands may be
nonstandard.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain

open CoreSearch

variable {C : Chain .recursion} {Γ : Ctx} {e : Assignment C.tower Γ}

theorem val_add (i j : Term Γ N) :
    C.val e (add i j) = C.plus (C.val e i) (C.val e j) := by
  have t : C.tab (fun _ : C.Num => C.tab C.succ) = C.val e inc := by
    apply tab_eq
    intro x
    symm
    apply tab_eq
    intro y
    obtain ⟨a,rfl⟩ := embed_surjective C N x
    obtain ⟨b,rfl⟩ := embed_surjective C N y
    rw [inc,val_lam,val_lam,val_succ]
    rfl
  rw [add,val_recursor,plus,loop,t]

theorem val_meet (x y : Term Γ R) (i : C.Num) :
    apply C (C.val e (meet x y)) i = C.zero ↔
    apply C (C.val e x) i = C.zero ∧ apply C (C.val e y) i = C.zero := by
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  rw [meet,val_lam,val_add,plus_eq_zero,val_app,val_app,val_wk,val_wk]
  rfl

theorem val_opposite (x : Term Γ R) (i : C.Num) :
    apply C (C.val e (opposite x)) i = C.zero ↔ apply C (C.val e x) i ≠ C.zero := by
  obtain ⟨a,rfl⟩ := embed_surjective C N i
  have d := proof (C := C) (e := Assignment.cons a e)
    (flip_iff (H := []) (x.wk.app (.var .zero))) (by simp)
  rw [holds_iff,holds_neg,Search.isZero,Search.isZero,holds_eq,holds_eq,val_app,val_wk] at d
  rw [opposite,val_lam]
  exact d

variable {u : Var Γ F} {x y : Elem C R}

theorem filter_unbounded (h : C.Holds e (freeness u))
    (hx : apply C (embed C (e u)) x = C.zero) (k : C.Num) :
    ∃ m, apply C x (C.plus (C.succ k) m) = C.zero := by
  obtain ⟨a,rfl⟩ := embed_surjective C R x
  obtain ⟨b,rfl⟩ := embed_surjective C N k
  have unb := (holds_and.mp (holds_and.mp h).1).2
  have d := holds_imp.mp (holds_all.mp unb a) (holds_eq.mpr hx)
  obtain ⟨m,hm⟩ := holds_ex.mp (holds_all.mp d b)
  refine ⟨embed C m,?_⟩
  rw [Search.isZero,holds_eq,val_app,val_add,val_succ] at hm
  exact hm

theorem filter_joint (h : C.Holds e (freeness u))
    (hx : apply C (embed C (e u)) x = C.zero) (hy : apply C (embed C (e u)) y = C.zero)
    (k : C.Num) : ∃ m, apply C x (C.plus (C.succ k) m) = C.zero ∧
      apply C y (C.plus (C.succ k) m) = C.zero := by
  obtain ⟨a,rfl⟩ := embed_surjective C R x
  obtain ⟨b,rfl⟩ := embed_surjective C R y
  have both := (holds_and.mp (holds_and.mp (holds_and.mp h).2).2).1
  have d := holds_imp.mp (holds_imp.mp (holds_all.mp (holds_all.mp both a) b)
    (holds_eq.mpr hx)) (holds_eq.mpr hy)
  have he := holds_eq.mp d
  rw [val_app] at he
  obtain ⟨m,hm⟩ := filter_unbounded h he k
  exact ⟨m,(val_meet _ _ _).mp hm⟩

theorem filter_complement (h : C.Holds e (freeness u))
    (hx : apply C (embed C (e u)) x ≠ C.zero) :
    ∃ y : Elem C R, apply C (embed C (e u)) y = C.zero ∧
      ∀ i, apply C y i = C.zero ↔ apply C x i ≠ C.zero := by
  obtain ⟨a,rfl⟩ := embed_surjective C R x
  have either := holds_or.mp (holds_all.mp (holds_and.mp (holds_and.mp h).1).1 a)
  have d := holds_eq.mp (either.resolve_left fun g => hx (holds_eq.mp g))
  rw [val_app] at d
  exact ⟨_,d,val_opposite _⟩

theorem filter_opposite (h : C.Holds e (freeness u)) (x y : Elem C R) (k : C.Num)
    (op : ∀ m, apply C x (C.plus (C.succ k) m) = C.zero ↔
      apply C y (C.plus (C.succ k) m) ≠ C.zero) :
    apply C (embed C (e u)) x = C.zero ↔ apply C (embed C (e u)) y ≠ C.zero := by
  constructor
  · intro hx hy
    obtain ⟨m,a,b⟩ := filter_joint h hx hy k
    exact (op m).mp a b
  · intro hy
    by_contra hx
    obtain ⟨a,ha,da⟩ := filter_complement h hx
    obtain ⟨b,hb,db⟩ := filter_complement h hy
    obtain ⟨m,ea,eb⟩ := filter_joint h ha hb k
    exact (da _).mp ea ((op m).mpr ((db _).mp eb))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Chain
