module

public import Idempotent_Ultrafilters.LambdaBareSum

/-! # Internal order by differences -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

noncomputable section

variable {C : Chain .recursion}

namespace Chain

variable (C)

def Le (x y : C.Num) := ∃ i, C.plus x i = y
def Lt (x y : C.Num) := C.Le (C.succ x) y

theorem cancel {a b c : C.Num} (e : C.plus a b = C.plus a c) : b = c := by
  have h : ∀ i, C.plus i b = C.plus i c → b = c := by
    refine Checkable.induct (P := fun i => C.plus i b = C.plus i c → b = c)
      (((Poly.last.plus (.const _)).eq (Poly.last.plus (.const _))).imp (.const _)) ?_ ?_
    · simp
    intro j ih hj
    rw [succ_plus,succ_plus] at hj
    exact ih (C.succ_inj hj)
  exact h a e

variable {C} {i j k : C.Num}

theorem Le.trans (h : C.Le i j) (g : C.Le j k) : C.Le i k := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨C.plus a b,(C.plus_assoc ..).symm⟩

theorem Le.antisymm (h : C.Le i j) (g : C.Le j i) : i = j := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := g
  rw [plus_assoc] at hb
  have ha := ((C.plus_eq_zero a b).mp (C.cancel (hb.trans (C.plus_zero i).symm))).1
  rw [ha,plus_zero]

theorem Le.succ (h : C.Le i j) : C.Le (C.succ i) (C.succ j) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,C.succ_plus ..⟩

theorem Le.of_succ (h : C.Le (C.succ i) (C.succ j)) : C.Le i j := by
  obtain ⟨a,e⟩ := h
  rw [succ_plus] at e
  exact ⟨a,C.succ_inj e⟩

variable (C)

theorem le_refl (i : C.Num) : C.Le i i := ⟨C.zero,C.plus_zero _⟩

theorem zero_le (i : C.Num) : C.Le C.zero i := ⟨i,C.zero_plus i⟩

theorem le_succ (i : C.Num) : C.Le i (C.succ i) :=
  ⟨C.one,(C.plus_succ _ _).trans (congrArg _ (C.plus_zero i))⟩

theorem not_lt_zero (i : C.Num) : ¬ C.Lt i C.zero := by
  rintro ⟨j,e⟩
  exact C.succ_ne_zero _ ((C.plus_eq_zero _ _).mp e).1

theorem lt_irrefl (i : C.Num) : ¬ C.Lt i i := by
  intro h
  have a := (C.le_succ i).antisymm h
  have b : C.plus i C.zero = C.plus i C.one := by rw [one,plus_succ,plus_zero]; exact a
  exact C.one_ne_zero (C.cancel b.symm)

variable {C}

theorem Lt.le (h : C.Lt i j) : C.Le i j := (C.le_succ _).trans h

theorem Lt.trans_le (h : C.Lt i j) (g : C.Le j k) : C.Lt i k := Le.trans h g

theorem Le.trans_lt (h : C.Le i j) (g : C.Lt j k) : C.Lt i k := h.succ.trans g

theorem Lt.not_ge (h : C.Lt i j) : ¬ C.Le j i := fun g => C.lt_irrefl _ (h.trans_le g)

theorem Le.split (h : C.Le i j) : i = j ∨ C.Lt i j := by
  obtain ⟨a,rfl⟩ := h
  rcases C.cases_num a with rfl|⟨k,rfl⟩
  · exact .inl (C.plus_zero _).symm
  exact .inr ⟨k,(C.succ_plus ..).trans (C.plus_succ ..).symm⟩

end Chain

theorem Poly.le [C.Selects] {x y : Args C Γ → C.Num} (hx : Poly C Γ x) (hy : Poly C Γ y) :
    Checkable C Γ fun v => C.Le (x v) (y v) :=
  Checkable.ex (P := fun v i => C.plus (x v) i = y v) ((hx.wk.plus Poly.last).eq hy.wk)

theorem Poly.lt [C.Selects] {x y : Args C Γ → C.Num} (hx : Poly C Γ x) (hy : Poly C Γ y) :
    Checkable C Γ fun v => C.Lt (x v) (y v) := hx.succ.le hy

namespace Chain

variable (C) [C.Selects]

theorem le_or_lt (x y : C.Num) : C.Le x y ∨ C.Lt y x := by
  have a : ∀ i, ∀ j, C.Le i j ∨ C.Lt j i := by
    refine Checkable.induct (P := fun i => ∀ j, C.Le i j ∨ C.Lt j i) ?_ ?_ ?_
    · exact Checkable.all (C := C) (Γ := [N]) (P := fun v j => C.Le v.2 j ∨ C.Lt j v.2)
        ((Poly.last.wk.le Poly.last).or (Poly.last.lt Poly.last.wk))
    · exact fun j => Or.inl (C.zero_le j)
    intro i ih j
    rcases C.cases_num j with rfl|⟨k,rfl⟩
    · exact .inr (C.zero_le i).succ
    exact (ih k).imp Le.succ Le.succ
  exact a x y

theorem le_total (x y : C.Num) : C.Le x y ∨ C.Le y x :=
  (C.le_or_lt x y).imp_right Lt.le

end Chain

end

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
