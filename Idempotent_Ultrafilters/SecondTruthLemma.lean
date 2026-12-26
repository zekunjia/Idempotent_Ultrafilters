module

public import Idempotent_Ultrafilters.SecondQuotient

/-! # Truth of ground formulas in the quotient model -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Second

open Lambda.Henkin

namespace Ground.Admissible

variable {H : List Form} {d : Atom → Prop} (h : Admissible H d)

theorem realization (v w : List Name) (p : Form) :
    p.holds h.system (v.map h.number) (w.map h.subset) ↔ (expand v w p).Sat d := by
  induction p generalizing v w with
  | eq a b =>
    rw [Form.holds,h.value,h.value]
    exact h.eq_iff _ _
  | mem t i => exact h.contains v w t i
  | neg p ih => exact not_congr (ih v w)
  | both p q ih jh => exact and_congr (ih v w) (jh v w)
  | ex p ih =>
    constructor
    · rintro ⟨a,g⟩
      obtain ⟨t,rfl⟩ := h.onto a
      exact h.apply (.introN p v w t) ((ih (t::v) w).mp g)
    · intro f
      exact ⟨h.number (.eps p v w),
        (ih (.eps p v w::v) w).mpr (h.apply (.chooseN p v w) f)⟩
  | setEx p ih =>
    constructor
    · rintro ⟨X,⟨t,rfl⟩,g⟩
      exact h.apply (.introS p v w t) ((ih v (t::w)).mp g)
    · intro f
      exact ⟨h.subset (.eps p v w),⟨_,rfl⟩,
        (ih v (.eps p v w::w)).mpr (h.apply (.chooseS p v w) f)⟩

private theorem cover {A B : Type} (f : A → B) (v : List B)
    (e : ∀ x ∈ v, x ∈ Set.range f) : ∃ w : List A, w.map f = v := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := e x (List.mem_cons_self ..)
    obtain ⟨ys,rfl⟩ := ih (fun t ht => e _ (List.mem_cons_of_mem _ ht))
    exact ⟨a::ys,rfl⟩

theorem schemes {p : Form} (m : Scheme.Axiom p) (v : List h.system.Num)
    (w : List (Set h.system.Num)) (hw : ∀ X ∈ w, X ∈ h.system.sets) :
    p.holds h.system v w := by
  obtain ⟨u,rfl⟩ := cover h.number v (fun t _ => h.onto t)
  obtain ⟨r,rfl⟩ := cover h.subset w hw
  exact (h.realization u r p).mpr (h (.scheme m u r))

end Ground.Admissible

end Idempotent_Ultrafilters.Higher.Second
