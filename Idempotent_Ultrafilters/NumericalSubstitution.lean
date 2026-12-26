module

public import Idempotent_Ultrafilters.NumericalZeros

/-! # Representability under simultaneous numerical substitution -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} {Γ Δ Θ : Ctx} {σ τ : Ty}

/-- The context supplies a list of slots; all their values here are
numbers. In particular no functional can occur as a free coordinate. -/
def Args (C : Frame indexed) : Ctx → Type
  | [] => Unit
  | _::Γ => Args C Γ × C.Num

def coord (C : Frame indexed) : {Γ : Ctx} → {σ : Ty} → Var Γ σ → Args C Γ → C.Num
  | _, _, .zero, x => x.2
  | _, _, .succ v, x => coord C v x.1

def Signal (C : Frame indexed) (Γ : Ctx) (s : C.Num → Args C Γ) :=
  ∀ {t} (v : Var Γ t), C.Realizes fun i => coord C v (s i)

/-- Substituting represented sequences for all arguments gives a
represented sequence. This requires neither functional abstraction
nor numerical choice. -/
def Poly (C : Frame indexed) (Γ : Ctx) (x : Args C Γ → C.Num) :=
  ∀ s, Signal C Γ s → C.Realizes fun i => x (s i)

namespace Poly

variable {x y : Args C Γ → C.Num}

theorem congr (d : Poly C Γ x) (e : ∀ a, x a = y a) : Poly C Γ y := funext e ▸ d

theorem var (v : Var Γ σ) : Poly C Γ (coord C v) := fun _ h => h v

theorem last : Poly C (σ::Γ) fun e => e.2 := .var .zero

theorem const (x : C.Num) : Poly C Γ fun _ => x := fun _ _ => C.constant x

theorem pre (d : Poly C Γ x) (r : Args C Δ → Args C Γ)
    (h : ∀ {t} (v : Var Γ t), Poly C Δ (fun e => coord C v (r e))) :
    Poly C Δ fun e => x (r e) :=
  fun s a => d (r ∘ s) (fun v => h v s a)

theorem wk (d : Poly C Γ x) : Poly C (τ::Γ) fun e => x e.1 :=
  d.pre (Δ := τ::Γ) (fun e => e.1) (fun v => .var v.succ)

theorem unary {f : ℕ → ℕ} (a : Poly C Γ x) (hf : Primrec f) :
    Poly C Γ fun e => C.unary hf (x e) := by
  intro s h
  obtain ⟨t,r⟩ := a s h
  obtain ⟨u,p⟩ := C.pointwise hf t
  exact ⟨u,fun i => (p i).trans (congrArg _ (r i))⟩

theorem binary {f : ℕ → ℕ → ℕ} (a : Poly C Γ x) (hf : Primrec₂ f) (b : Poly C Γ y) :
    Poly C Γ fun e => C.binary hf (x e) (y e) := by
  intro s h
  obtain ⟨t,r⟩ := a s h
  obtain ⟨u,p⟩ := b s h
  obtain ⟨v,q⟩ := C.zip hf t u
  exact ⟨v,fun i => (q i).trans (congrArg₂ _ (r i) (p i))⟩

theorem succ (a : Poly C Γ x) : Poly C Γ fun e => C.succ (x e) :=
  (a.unary Primrec.succ).congr fun _ => C.unary_succ _

theorem read (g : C.Real) (a : Poly C Γ x) : Poly C Γ fun e => C.read g (x e) := by
  intro s h
  obtain ⟨t,r⟩ := a s h
  obtain ⟨u,p⟩ := C.compose g t
  exact ⟨u,fun i => (p i).trans (congrArg _ (r i))⟩

theorem to_function {f : C.Num → C.Num} (a : Poly C [N] (fun e => f e.2)) :
    ∃ g : C.Real, ∀ i, C.read g i = f i := by
  apply a (fun i => ((),i))
  intro t v
  cases v with
  | zero => exact C.identity
  | succ v => nomatch v

end Poly

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
