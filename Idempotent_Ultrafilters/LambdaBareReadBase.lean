module

public import Idempotent_Ultrafilters.LambdaBareOrder
public import Idempotent_Ultrafilters.LambdaBarePair
public import Idempotent_Ultrafilters.LambdaInvariance

/-!
# Numerical observations of a varying input real

Each observation is internal under polynomial variation of the parameters.
At each input its value is fixed by an internal initial segment, whose
length need not be given uniformly.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

variable {Γ : Ctx} {C : Chain .recursion}

structure LocallyRead (C : Chain .recursion) (f : C.Num → Elem C R → C.Num) : Prop where
  poly : ∀ {Δ : Ctx} {i : Args C Δ → C.Num} {x : Args C Δ → Elem C R},
    Poly C Δ i → Poly C Δ x → Poly C Δ (fun v => f (i v) (x v))
  local_eq : ∀ i x, ∃ k : C.Num, ∀ y : Elem C R,
    (∀ j, C.Lt j k → apply C x j = apply C y j) → f i x = f i y

namespace LocallyRead

variable {f g : C.Num → Elem C R → C.Num}

theorem congr (h : LocallyRead C f) (e : ∀ i x, f i x = g i x) : LocallyRead C g :=
  (show f = g from funext fun i => funext (e i)) ▸ h

theorem const (n : C.Num) : LocallyRead C fun _ _ => n :=
  ⟨fun _ _ => .const _,fun _ _ => ⟨C.zero,fun _ _ => rfl⟩⟩

theorem unary (h : LocallyRead C f) (a : Elem C R) :
    LocallyRead C fun i x => apply C a (f i x) := by
  refine ⟨fun hi hx => (Poly.const a).app (h.poly hi hx),?_⟩
  intro i x
  obtain ⟨k,hk⟩ := h.local_eq i x
  exact ⟨k,fun y e => congrArg (apply C a) (hk y e)⟩

theorem succ (h : LocallyRead C f) : LocallyRead C fun i x => C.succ (f i x) :=
  h.unary C.suc

variable [C.Selects]

private theorem common (a b : C.Num) : ∃ k, C.Le a k ∧ C.Le b k :=
  (C.le_total a b).elim (fun h => ⟨b,h,C.le_refl _⟩) (fun h => ⟨a,C.le_refl _,h⟩)

theorem binary (h : LocallyRead C f) (d : LocallyRead C g) (a : Elem C (N ⇒ₜ R)) :
    LocallyRead C fun i x => apply C (apply C a (f i x)) (g i x) := by
  refine ⟨fun hi hx => ((Poly.const a).app (h.poly hi hx)).app (d.poly hi hx),?_⟩
  intro i x
  obtain ⟨k,hk⟩ := h.local_eq i x
  obtain ⟨l,hl⟩ := d.local_eq i x
  obtain ⟨m,hkm,hlm⟩ := common k l
  refine ⟨m,fun y e => ?_⟩
  rw [hk y (fun j r => e j (r.trans_le hkm)),hl y (fun j r => e j (r.trans_le hlm))]

theorem query (h : LocallyRead C f) : LocallyRead C fun i x => apply C x (f i x) := by
  refine ⟨fun hi hx => hx.app (h.poly hi hx),?_⟩
  intro i x
  obtain ⟨k,hk⟩ := h.local_eq i x
  obtain ⟨m,hkm,hm⟩ := common k (C.succ (f i x))
  refine ⟨m,fun y e => ?_⟩
  rw [← hk y (fun j r => e j (r.trans_le hkm))]
  exact e _ hm

theorem fst (h : LocallyRead C f) : LocallyRead C fun i x => f (C.fst i) x :=
  ⟨fun hi hx => h.poly hi.fst hx,fun i => h.local_eq (C.fst i)⟩

end LocallyRead

/-- A number variable may be any local observation. Each real variable
denotes either the varying input or a fixed real. -/
structure ReadEnv (C : Chain .recursion) {Γ : Ctx}
    (e : C.Num → Elem C R → Assignment C.tower Γ) : Prop where
  num : ∀ v : Var Γ N, LocallyRead C fun i x => embed C (e i x v)
  real : ∀ v : Var Γ R, (∀ i x, embed C (e i x v) = x) ∨
    ∃ y : Elem C R, ∀ i x, embed C (e i x v) = y

namespace ReadEnv

theorem input (e : Assignment C.tower Γ) :
    ReadEnv C (fun _ x => Assignment.cons (repr C x) e) := by
  constructor
  · intro v
    cases v with
    | succ v => exact .const (embed C (e v))
  intro v
  cases v with
  | zero => exact .inl fun _ x => embed_repr C x
  | succ v => exact .inr ⟨embed C (e v),fun _ _ => rfl⟩

theorem next [C.Selects] {e : C.Num → Elem C R → Assignment C.tower Γ} (h : ReadEnv C e) :
    ReadEnv C (fun i x => Assignment.cons (repr C (C.snd i)) (e (C.fst i) x)) := by
  constructor
  · intro v
    cases v with
    | zero =>
      have d : LocallyRead C fun i _ => C.snd i :=
        ⟨fun hi _ => hi.snd,fun _ _ => ⟨C.zero,fun _ _ => rfl⟩⟩
      exact d.congr (fun i _ => (embed_repr C (C.snd i)).symm)
    | succ v => exact (h.num v).fst
  intro v
  cases v with
  | succ v =>
    rcases h.real v with d|⟨y,d⟩
    · exact .inl fun i x => d (C.fst i) x
    exact .inr ⟨y,fun i x => d (C.fst i) x⟩

end ReadEnv

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
