module

public import Idempotent_Ultrafilters.Parameters
public import Idempotent_Ultrafilters.UniverseTransitive

/-! # Closure under definitions and relativization -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

open Set

variable {S : Set V} {n k : ℕ} {x : V}

def hullOf (M S : Set V) : Set V :=
  {a ∈ M | Named M S (fun v : Env 1 => v 0 = a)}

theorem hull_intro (hx : x ∈ M ∩ S) : x ∈ hullOf M S :=
  ⟨hx.1,(top M S 0).eq (Expr.param hx)⟩

theorem hull_expr (hx : x ∈ hullOf M S) : Expr M S (fun _ : Env n => x) :=
  ⟨fun _ _ => hx.1,hx.2.reindex (fun _ => 0)⟩

theorem Named.instantiate {N : Set V}
    (sub : N ⊆ M)
    (hn : ∀ {l : ℕ} {f : Env l → V}, Expr M S f → Named M S (fun v => f v ∈ N))
    (φ : Formula n) {e : Env k → Env n} (he : ∀ i, Expr M S (fun v => e v i)) :
    Named M S (fun v => φ.sat N (e v)) := by
  induction φ generalizing k with
  | eq i j => exact (he i).eq (he j)
  | mem i j => exact (he i).mem (he j)
  | neg _ ih => exact (ih he).neg
  | and _ _ ih jh => exact (ih he).and (jh he)
  | @ex n φ ih =>
    have hq : ∀ i : Fin (n+1), Expr M S (fun v : Env (k+1) => (Fin.cons (v 0) (e (drop v)) : Env (n+1)) i) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using top M S k
      | succ i => simpa only [Fin.cons_succ] using (he i).weaken
    apply ((hn (top M S k)).and (ih (e := fun v => Fin.cons (v 0) (e (drop v))) hq)).ex.congr
    intro v _
    simp only [Fin.cons_zero,drop_cons,Formula.sat]
    constructor
    · rintro ⟨a,_,ha,hφ⟩
      exact ⟨a,ha,hφ⟩
    · rintro ⟨a,ha,hφ⟩
      exact ⟨a,sub ha,ha,hφ⟩

theorem Named.bind {P : Env 1 → Prop} (hp : Named M S P)
    {f : Env n → V} (hf : Expr M S f) :
    Named M S (fun v => P (fun _ => f v)) := by
  apply (hf.bind (hp.reindex (fun _ => 0))).congr
  intro v _
  simp [Function.comp_def]

theorem Named.flatten {P : Env n → Prop} (hp : Named M (hullOf M S) P) :
    Named M S P := by
  obtain ⟨k,a,ha,φ,hφ⟩ := hp
  have mem {l : ℕ} {f : Env l → V} (hf : Expr M S f) :
      Named M S (fun v => f v ∈ M) :=
    (hf.eq hf).congr fun v hv => iff_of_true rfl (hf.closed v hv)
  have he : ∀ i : Fin (n+k), Expr M S (fun v : Env n => Fin.append v a i) := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using Expr.var M S i
    | right i => simpa only [Fin.append_right] using hull_expr (n := n) (ha i).2
  exact (instantiate Subset.rfl mem φ (e := fun v => Fin.append v a) he).congr
    (fun v hv => (hφ v hv).symm)

theorem hull_by_membership (h : TransitiveZF M) (hx : x ∈ M)
    (hp : Named M S (fun v : Env 1 => v 0 ∈ x)) : x ∈ hullOf M S := by
  refine ⟨hx,?_⟩
  apply ((((top M S 1).mem (top M S 0).weaken).iff (hp.bind (top M S 1))).all).congr
  intro v hv
  simp only [drop_cons,Fin.cons_zero]
  exact ⟨h.extensionality (hv 0) hx,fun e _ _ => by rw [e]⟩

end Idempotent_Ultrafilters.Universe
