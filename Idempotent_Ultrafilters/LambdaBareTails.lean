module

public import Idempotent_Ultrafilters.LambdaBareFilter

/-! # The order of zero sets beyond an arbitrary internal bound -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

open CoreSearch

namespace Chain

variable {e : Assignment C.tower Γ} {u : Var Γ F} {x y : Elem C R}

theorem filter_tail_mono (h : C.Holds e (freeness u)) (k : C.Num)
    (sub : ∀ m, apply C x (C.plus (C.succ k) m) = C.zero →
      apply C y (C.plus (C.succ k) m) = C.zero)
    (hx : apply C (embed C (e u)) x = C.zero) :
    apply C (embed C (e u)) y = C.zero := by
  by_contra hn
  obtain ⟨z,hz,e⟩ := filter_complement h hn
  obtain ⟨m,a,b⟩ := filter_joint h hx hz k
  exact (e _).mp b (sub m a)

theorem filter_tail_congr (h : C.Holds e (freeness u)) (k : C.Num)
    (eq : ∀ m, apply C x (C.plus (C.succ k) m) = C.zero ↔
      apply C y (C.plus (C.succ k) m) = C.zero) :
    apply C (embed C (e u)) x = C.zero ↔ apply C (embed C (e u)) y = C.zero :=
  ⟨filter_tail_mono h k (fun m => (eq m).mp),filter_tail_mono h k (fun m => (eq m).mpr)⟩

end Chain

def tailZero (x : Term Γ R) (k : Term Γ N) : Form (N::Γ) :=
  Search.isZero (.app x.wk (add (.succ k.wk) (.var .zero)))

theorem tailZero_iff {e : Assignment C.tower Γ} (x : Term Γ R) (k : Term Γ N)
    (m : Thread C.tower N) :
    C.Holds (Assignment.cons m e) (tailZero x k) ↔
      apply C (C.val e x) (C.plus (C.succ (C.val e k)) (embed C m)) = C.zero := by
  rw [tailZero,Search.isZero,Chain.holds_eq,Chain.val_app,Chain.val_add,Chain.val_succ,
    Chain.val_wk,Chain.val_wk]
  exact Iff.rfl

theorem tail_subset (u : Var Γ F) (x y : Term Γ R) (k : Term Γ N) :
    Bare [freeness u, .all N (.imp (tailZero x k) (tailZero y k))]
      (.imp (mem (.var u) x) (mem (.var u) y)) := by
  apply (allLogic .recursion).complete
  intro M e h
  have a := h _ (List.mem_cons_self ..)
  have b := Chain.holds_all.mp (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [Chain.holds_imp,mem,mem,Chain.holds_eq,Chain.holds_eq]
  apply Chain.filter_tail_mono (u := u) (x := Chain.val M e x) (y := Chain.val M e y)
    a (Chain.val M e k)
  intro i
  obtain ⟨w,rfl⟩ := embed_surjective M N i
  exact fun g => (tailZero_iff _ _ _).mp (Chain.holds_imp.mp (b w) ((tailZero_iff _ _ _).mpr g))

theorem tail_equal (u : Var Γ F) (x y : Term Γ R) (k : Term Γ N) :
    Bare [freeness u, .all N ((tailZero x k).iff (tailZero y k))]
      ((mem (.var u) x).iff (mem (.var u) y)) := by
  apply (allLogic .recursion).complete
  intro M e h
  have a := h _ (List.mem_cons_self ..)
  have b := Chain.holds_all.mp (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [Chain.holds_iff,mem,mem,Chain.holds_eq,Chain.holds_eq]
  apply Chain.filter_tail_congr (u := u) (x := Chain.val M e x) (y := Chain.val M e y)
    a (Chain.val M e k)
  intro i
  obtain ⟨w,rfl⟩ := embed_surjective M N i
  exact (tailZero_iff x k w).symm.trans ((Chain.holds_iff.mp (b w)).trans (tailZero_iff y k w))

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
