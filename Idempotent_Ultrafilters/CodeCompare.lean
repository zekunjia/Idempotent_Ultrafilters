module

public import Idempotent_Ultrafilters.CodeGrid
public import Idempotent_Ultrafilters.CodeBefore
public import Idempotent_Ultrafilters.CodeOrder
public import Idempotent_Ultrafilters.CodeReal

/-! # Comparing reals by a second-order certificate -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

def First (r : Set ℕ) (E R : Columns) (X Y : Set ℕ) : Prop :=
  (∃ u, Represents r E R Y u) ∧
  ∃ t, Represents r E R X t ∧ ∀ u, Represents r E R Y u → Prior r t u

theorem first_iff {r : Set ℕ} (h : NatOrder r) {E R : Columns} (hg : Grid r E R)
    (X Y : Set ℕ) : First r E R X Y ↔ EarlierCode r h X Y := by
  let _ : LinearOrder ℕ := h.order
  let _ : LT ℕ := h.order.toLT
  let _ : WellFoundedLT ℕ := h.wf
  have d := (grid_iff h E R).mp hg
  have rep (Z : Set ℕ) (t : Name ℕ) :
      Represents r E R Z t ↔ t.Valid ∧ value t = Universe.real Z :=
    (represents_iff h E R Z t).trans d.real_spec
  unfold First EarlierCode ComesFirst domain
  simp only [rep, prior_iff h, Set.mem_ofPred_eq, and_assoc, and_imp]

def Certificate (X Y : Set ℕ) : Prop :=
  ∃ r E R, NatOrder r ∧ Grid r E R ∧ First r E R X Y

theorem certificate_iff (X Y : Set ℕ) : Certificate X Y ↔ Rel X Y := by
  rw [rel_code]
  constructor
  · rintro ⟨r,E,R,h,hg,hf⟩
    exact ⟨r,h,(first_iff h hg X Y).mp hf⟩
  rintro ⟨r,h,he⟩
  let _ : LinearOrder ℕ := h.order
  let _ : LT ℕ := h.order.toLT
  let _ : WellFoundedLT ℕ := h.wf
  let E : Columns := {p | value p.1 = value p.2}
  let R : Columns := {p | value p.1 ∈ value p.2}
  have hg : Grid r E R := (grid_iff h E R).mpr (canonical_diagram ℕ)
  exact ⟨r,E,R,h,hg,(first_iff h hg X Y).mpr he⟩

variable {A : Type} {c : Ctx A} {r X Y : A → Set ℕ} {E R : A → Columns}

theorem D.first (hr : S c r) (he : S c E) (hm : S c R) (hx : S c X) (hy : S c Y) :
    D c fun a => First (r a) (E a) (R a) (X a) (Y a) := by
  unfold First
  apply D.conj
  · apply D.ex
    exact D.represents hr.num he.num hm.num hy.num T.var
  apply D.ex
  apply D.conj (D.represents hr.num he.num hm.num hx.num T.var)
  apply D.all
  exact (D.represents hr.num.num he.num.num hm.num.num hy.num.num T.var).imp
    (D.prior hr.num.num T.var.num T.var)

theorem D.certificate (hx : S c X) (hy : S c Y) :
    D c fun a => Certificate (X a) (Y a) := by
  unfold Certificate
  apply D.exSet
  apply D.exSet
  apply D.exSet
  exact (D.natOrder S.var.set.set).conj ((D.grid S.var.set.set S.var.set S.var).conj
    (D.first S.var.set.set S.var.set S.var hx.set.set.set hy.set.set.set))

open Mixed

theorem plain : PlainOrder Rel := by
  let c : Ctx (Set ℕ × Set ℕ) := ⟨0, 2, fun p v => v.2 0 = p.1 ∧ v.2 1 = p.2⟩
  have hx : S c Prod.fst := by
    refine ⟨(0 : Fin 2), fun a v h x => ?_⟩
    rw [h.1]; rfl
  have hy : S c Prod.snd := by
    refine ⟨(1 : Fin 2), fun a v h x => ?_⟩
    rw [h.2]; rfl
  obtain ⟨q,⟨φ,hp,he⟩,hq⟩ := D.certificate hx hy
  exact ⟨φ,hp,fun X Y => (certificate_iff X Y).symm.trans
    ((hq (X,Y) (Fin.elim0,push X (push Y Fin.elim0)) ⟨rfl,rfl⟩).trans (he _))⟩

end Idempotent_Ultrafilters.Constructible
