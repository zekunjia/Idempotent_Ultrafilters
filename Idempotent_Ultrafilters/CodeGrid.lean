module

public import Idempotent_Ultrafilters.CodeEvaluation
public import Idempotent_Ultrafilters.LevelDiagram

/-! # Definability of the diagram constraints -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

abbrev Columns := Set (Name ℕ × Name ℕ)

def Grid (r : Set ℕ) (E R : Columns) : Prop :=
  (∀ s, Good r s → (s,s) ∈ E) ∧
  (∀ s t, Good r s → Good r t → (s,t) ∈ E → (t,s) ∈ E) ∧
  (∀ s t u, Good r s → Good r t → Good r u → (s,t) ∈ E → (t,u) ∈ E → (s,u) ∈ E) ∧
  (∀ s t u v, Good r s → Good r t → Good r u → Good r v →
    (s,t) ∈ E → (u,v) ∈ E → ((s,u) ∈ R ↔ (t,v) ∈ R)) ∧
  (∀ s t, Good r s → Good r t → ((s,t) ∈ E ↔ ∀ u, Good r u → ((u,s) ∈ R ↔ (u,t) ∈ R))) ∧
  (∀ s t, Good r s → Good r t → (s,t) ∈ R →
    ∃ u, Good r u ∧ L r u.level t.level ∧ (s,u) ∈ E) ∧
  (∀ s t, Good r s → Good r t → L r s.level t.level → ((s,t) ∈ R ↔ Reads r E R s t))

theorem grid_iff {r : Set ℕ} (h : NatOrder r) (E R : Columns) :
    Grid r E R ↔ @Diagram ℕ h.order (fun s t => (s,t) ∈ E) (fun s t => (s,t) ∈ R) := by
  let _ : LinearOrder ℕ := h.order
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩

variable {A : Type} {c : Ctx A} {r : A → Set ℕ} {E R : A → Columns}

theorem D.grid (hr : S c r) (he : S c E) (hm : S c R) :
    D c fun a => Grid (r a) (E a) (R a) := by
  unfold Grid
  apply D.conj
  · apply D.all
    apply D.imp (D.good hr.num T.var)
    exact ((T.var.pair T.var).mem he.num)
  apply D.conj
  · apply D.all; apply D.all
    apply D.imp (D.good hr.num.num T.var.num)
    apply D.imp (D.good hr.num.num T.var)
    exact ((T.var.num.pair T.var).mem he.num.num).imp ((T.var.pair T.var.num).mem he.num.num)
  apply D.conj
  · apply D.all; apply D.all; apply D.all
    apply D.imp (D.good hr.num.num.num T.var.num.num)
    apply D.imp (D.good hr.num.num.num T.var.num)
    apply D.imp (D.good hr.num.num.num T.var)
    exact ((T.var.num.num.pair T.var.num).mem he.num.num.num).imp (((T.var.num.pair T.var).mem he.num.num.num).imp ((T.var.num.num.pair T.var).mem he.num.num.num))
  apply D.conj
  · apply D.all; apply D.all; apply D.all; apply D.all
    apply D.imp (D.good hr.num.num.num.num T.var.num.num.num)
    apply D.imp (D.good hr.num.num.num.num T.var.num.num)
    apply D.imp (D.good hr.num.num.num.num T.var.num)
    apply D.imp (D.good hr.num.num.num.num T.var)
    exact ((T.var.num.num.num.pair T.var.num.num).mem he.num.num.num.num).imp (((T.var.num.pair T.var).mem he.num.num.num.num).imp (((T.var.num.num.num.pair T.var.num).mem hm.num.num.num.num).iff ((T.var.num.num.pair T.var).mem hm.num.num.num.num)))
  apply D.conj
  · apply D.all; apply D.all
    apply D.imp (D.good hr.num.num T.var.num)
    apply D.imp (D.good hr.num.num T.var)
    apply D.iff ((T.var.num.pair T.var).mem he.num.num)
    apply D.all
    apply D.imp (D.good hr.num.num.num T.var)
    exact ((T.var.pair T.var.num.num).mem hm.num.num.num).iff
      ((T.var.pair T.var.num).mem hm.num.num.num)
  apply D.conj
  · apply D.all; apply D.all
    apply D.imp (D.good hr.num.num T.var.num)
    apply D.imp (D.good hr.num.num T.var)
    apply D.imp ((T.var.num.pair T.var).mem hm.num.num)
    apply D.ex
    apply D.conj (D.good hr.num.num.num T.var)
    exact (D.levels hr.num.num.num T.var T.var.num).conj
      ((T.var.num.num.pair T.var).mem he.num.num.num)
  apply D.all; apply D.all
  apply D.imp (D.good hr.num.num T.var.num)
  apply D.imp (D.good hr.num.num T.var)
  apply D.imp (D.levels hr.num.num T.var.num T.var)
  exact ((T.var.num.pair T.var).mem hm.num.num).iff (D.reads hr.num.num he.num.num hm.num.num T.var.num T.var)

end Idempotent_Ultrafilters.Constructible
