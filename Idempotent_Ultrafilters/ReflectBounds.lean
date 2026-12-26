module

public import Idempotent_Ultrafilters.UniverseCollection
public import Idempotent_Ultrafilters.UniverseZorn

/-!
# Uniform witness bounds for finite tuples

Collection for single arguments iterates to arbitrary finite arity.
At each step the collected object is a set of witnesses, not a function
choosing them. The assertion that a given set suffices as a bound remains
definable with parameters, so the induction itself requires no choice.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Reflection

open ForcingName

variable {M : Set V} {k n : ℕ} {X Y Z : V}

def Terms (M : Set V) {k n : ℕ} (v : Env k → Env n) : Prop :=
  ∀ i, Term M (fun w => v w i)

theorem Terms.cons {v : Env k → Env n} {x : Env k → V}
    (hv : Terms M v) (hx : Term M x) :
    Terms M (fun w => Fin.cons (x w) (v w)) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hx
  | succ i => simpa only [Fin.cons_succ] using hv i

theorem Terms.weaken {v : Env k → Env n} (hv : Terms M v) :
    Terms M (fun w : Env (k+1) => v (drop w)) := fun i => (hv i).weaken

/-- A fixed formula evaluated at a tuple of definable terms. -/
theorem sat_def (φ : Formula n) {v : Env k → Env n} (hv : Terms M v) :
    Definable M (fun w => φ.sat M (v w)) := by
  induction φ generalizing k with
  | eq i j => exact (hv i).eq (hv j)
  | mem i j => exact (hv i).mem (hv j)
  | neg a ih => exact (ih hv).neg
  | and a b ih jh => exact (ih hv).and (jh hv)
  | ex a ih =>
    simp only [Formula.sat]
    apply Hierarchy.exValue
    exact ih (hv.weaken.cons (first M k))

def Test (M : Set V) {n : ℕ} (P : Env n → V → Prop) :=
  ∀ {k : ℕ} {v : Env k → Env n} {y : Env k → V}, Terms M v → Term M y →
    Definable M (fun w => P (v w) (y w))

def Bounds (M : Set V) {n : ℕ} (P : Env n → V → Prop) (X Y : V) :=
  ∀ v, (∀ i, v i ∈ X) → (∃ y ∈ M, P v y) → ∃ y ∈ Y, P v y

variable {P : Env n → V → Prop}

theorem Bounds.mono (hb : Bounds M P X Y) (hs : Y ⊆ Z) : Bounds M P X Z := by
  intro v hv he
  obtain ⟨y,hy,hp⟩ := hb v hv he
  exact ⟨y,hs hy,hp⟩

theorem bounds_succ {Q : Env (n+1) → V → Prop} :
    Bounds M Q X Y ↔ ∀ x ∈ X, Bounds M (fun v y => Q (Fin.cons x v) y) X Y := by
  constructor
  · intro hb x hx v hv
    apply hb (Fin.cons x v)
    intro i
    cases i using Fin.cases <;> simp [hx,hv]
  · intro hb v hv he
    have eq : (Fin.cons (v 0) (drop v) : Env (n+1)) = v := by
      funext i
      cases i using Fin.cases <;> simp [drop]
    have ht := hb (v 0) (hv 0) (drop v) (fun i => hv i.succ)
    simp only [eq] at ht
    exact ht he

/-- Parameters in the outer environment may include earlier tuple entries. -/
theorem bounds_param (h : TransitiveZF M) {x y : Env k → V}
    (hx : Term M x) (hy : Term M y) (Q : Env k → Env n → V → Prop)
    (hq : ∀ {l : ℕ} (σ : Fin k → Fin l) {v : Env l → Env n} {z : Env l → V},
      Terms M v → Term M z → Definable M (fun w => Q (w ∘ σ) (v w) (z w))) :
    Definable M (fun w => Bounds M (Q w) (x w) (y w)) := by
  induction n generalizing k with
  | zero =>
    have d := hq (Fin.succ : Fin k → Fin (k+1)) (v := fun _ => Fin.elim0)
      (fun i => Fin.elim0 i) (first M k)
    have t := (Hierarchy.exValue (fun w z => Q w Fin.elim0 z) d).imp
      (Tower.bex h hy (fun w z => Q w Fin.elim0 z) d)
    apply t.congr
    intro w _
    constructor
    · intro b v _
      have e : v = Fin.elim0 := funext fun i => Fin.elim0 i
      rwa [e]
    · exact fun b => b Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    let T (w : Env (k+1)) (v : Env n) (z : V) := Q (drop w) (Fin.cons (w 0) v) z
    have d : Definable M (fun w : Env (k+1) =>
        Bounds M (T w) (x (drop w)) (y (drop w))) := by
      apply ih hx.weaken hy.weaken T
      intro l σ v z hv hz
      exact hq (fun i => σ i.succ) (hv.cons (Term.var M (σ 0))) hz
    have t := Tower.ball h hx (fun w u =>
      Bounds M (fun v z => Q w (Fin.cons u v) z) (x w) (y w)) d
    exact t.congr fun _ _ => bounds_succ.symm

theorem bounds_def (h : TransitiveZF M) (hp : Test M P) {x y : Env k → V}
    (hx : Term M x) (hy : Term M y) :
    Definable M (fun w => Bounds M P (x w) (y w)) :=
  bounds_param h hx hy (fun _ => P) fun {_} _ {_ _} hv hz => hp hv hz

theorem witnesses (h : TransitiveZF M) (hp : Test M P) (hx : X ∈ M) :
    ∃ Y ∈ M, Bounds M P X Y := by
  induction n with
  | zero =>
    by_cases he : ∃ y ∈ M, P Fin.elim0 y
    · obtain ⟨y,hy,he⟩ := he
      refine ⟨_,h.pairing _ hy _ hy,fun v _ _ => ⟨y,ZFSet.mem_pair.mpr (Or.inl rfl),?_⟩⟩
      rwa [show v = Fin.elim0 from funext fun i => Fin.elim0 i]
    · refine ⟨∅,h.empty,fun v _ hv => ?_⟩
      rw [show v = Fin.elim0 from funext fun i => Fin.elim0 i] at hv
      exact (he hv).elim
  | succ n ih =>
    let Q (a : V) (v : Env n) (z : V) := P (Fin.cons a v) z
    let R (a Y : V) := Bounds M (Q a) X Y
    have hr : Definable M (fun w : Env 2 => R (w 1) (w 0)) := by
      apply bounds_param h (Term.param hx) (first M 1) (fun w => Q (w 1))
      intro l σ v z hv hz
      exact hp (hv.cons (Term.var M (σ 1))) hz
    have total (a : V) (ha : a ∈ X) : ∃ Y ∈ M, R a Y := by
      apply ih (P := Q a)
      intro l v z hv hz
      exact hp (hv.cons (Term.param (h.transitive hx ha))) hz
    obtain ⟨B,hb,hB⟩ := collect h hr hx total
    refine ⟨_,h.unions B hb,bounds_succ.mpr ?_⟩
    intro a ha
    obtain ⟨Y,hy,he⟩ := hB a ha
    exact Bounds.mono he (fun _ hu => ZFSet.mem_sUnion.mpr ⟨_,hy,hu⟩)

end Idempotent_Ultrafilters.Universe.Reflection
