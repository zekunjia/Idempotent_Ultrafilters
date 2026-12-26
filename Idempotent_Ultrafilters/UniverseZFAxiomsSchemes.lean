module

public import Idempotent_Ultrafilters.UniverseZFAxiomsBase

/-! # Separation and functional replacement with arbitrary parameters -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.ZFSyntax

open ForcingName

variable {n : ℕ} {M : Set V}

/-- The original parameter slots follow the three newly bound variables. -/
def separation (p : Formula (n+1)) : Formula n :=
  all (.ex (all (bicond (.mem 0 1) (.and (.mem 0 2)
    (subst p (Fin.cons 0 fun i => i.succ.succ.succ))))))

/-- The two arguments of the graph are x and y, with y in the first slot. -/
def edge (p : Formula (n+2)) {k : ℕ} (x y : Fin k) (u : Fin n → Fin k) : Formula k :=
  subst p (Fin.cons y (Fin.cons x u))

def functional (p : Formula (n+2)) : Formula (n+1) :=
  all (implies (.mem 0 1) (.ex (.and
    (edge p 1 0 fun i => i.succ.succ.succ)
    (all (implies (edge p 2 0 fun i => i.succ.succ.succ.succ) (.eq 0 1))))))

def image (p : Formula (n+2)) : Formula (n+1) :=
  .ex (all (bicond (.mem 0 1) (.ex (.and (.mem 0 3)
    (edge p 0 1 fun i => i.succ.succ.succ.succ)))))

def replacement (p : Formula (n+2)) : Formula n :=
  all (implies (functional p) (image p))

theorem sat_edge (p : Formula (n+2)) {k : ℕ} (x y : Fin k) (u : Fin n → Fin k)
    (v : Env k) : (edge p x y u).sat M v ↔ Graph M p (v ∘ u) (v x) (v y) := by
  rw [edge,sat_subst,Fin.comp_cons,Fin.comp_cons]
  rfl

private theorem shift3 (a : Env n) (x y z : V) :
    Fin.cons z (Fin.cons y (Fin.cons x a)) ∘ (fun i : Fin n => i.succ.succ.succ) = a := by
  funext i
  simp

private theorem shift4 (a : Env n) (x y z w : V) :
    Fin.cons w (Fin.cons z (Fin.cons y (Fin.cons x a))) ∘
      (fun i : Fin n => i.succ.succ.succ.succ) = a := by
  funext i
  simp

theorem sat_separation (p : Formula (n+1)) (a : Env n) :
    (separation p).sat M a ↔
      ∀ x ∈ M, ∃ z ∈ M, ∀ y ∈ M, y ∈ z ↔ y ∈ x ∧ p.sat M (Fin.cons y a) := by
  simp only [separation,sat_all,sat_bicond,Formula.sat,sat_subst,Fin.comp_cons,shift3]
  rfl

theorem sat_functional (p : Formula (n+2)) (a : Env n) (u : V) :
    (functional p).sat M (Fin.cons u a) ↔
      ∀ x ∈ M, x ∈ u → ∃! y, y ∈ M ∧ Graph M p a x y := by
  simp only [functional,sat_all,sat_implies,Formula.sat,sat_edge,shift3,shift4]
  change (∀ x ∈ M, x ∈ u → ∃ y ∈ M, Graph M p a x y ∧
    ∀ z ∈ M, Graph M p a x z → z = y) ↔ _
  exact forall_congr' fun x => forall_congr' fun _ => imp_congr Iff.rfl
    ⟨fun ⟨y,hy,g,e⟩ => ⟨y,⟨hy,g⟩,fun z h => e z h.1 h.2⟩,
     fun ⟨y,⟨hy,g⟩,e⟩ => ⟨y,hy,g,fun z hz f => e z ⟨hz,f⟩⟩⟩

theorem sat_image (p : Formula (n+2)) (a : Env n) (u : V) :
    (image p).sat M (Fin.cons u a) ↔
      ∃ v ∈ M, ∀ y ∈ M, y ∈ v ↔ ∃ x ∈ M, x ∈ u ∧ Graph M p a x y := by
  simp only [image,sat_all,sat_bicond,Formula.sat,sat_edge,shift4]
  rfl

theorem sat_replacement (p : Formula (n+2)) (a : Env n) :
    (replacement p).sat M a ↔ ∀ u ∈ M,
      (∀ x ∈ M, x ∈ u → ∃! y, y ∈ M ∧ Graph M p a x y) →
      ∃ v ∈ M, ∀ y ∈ M, y ∈ v ↔ ∃ x ∈ M, x ∈ u ∧ Graph M p a x y := by
  simp only [replacement,sat_all,sat_implies,sat_functional,sat_image]

end Idempotent_Ultrafilters.Universe.ZFSyntax
