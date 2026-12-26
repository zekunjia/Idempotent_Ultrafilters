module

public import Idempotent_Ultrafilters.CodeContext

/-! # Arithmetic coding of variables and pairs -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Mixed Bases

variable {A α β : Type} [Coded α] [Coded β] {c : Ctx A}
  {x y : A → α} {f g : A → ℕ} {X : A → Set α} {P Q : A → Prop}

theorem T.var : T (c.num α) Prod.snd := ⟨.var 0, fun _ _ h => h.2⟩
theorem S.var : S (c.set α) Prod.snd := ⟨0, fun _ _ h => h.2⟩

theorem T.num (h : T c x) : T (c.num β) (fun p => x p.1) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t.liftBy Fin.succ, fun p v hv => ?_⟩
  rw [Term.lift_eval]
  exact ht p.1 (restNat v) hv.1

theorem T.set (h : T c x) : T (c.set β) (fun p => x p.1) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun _ v hv => ht _ (restSet v) hv.1⟩

theorem S.num (h : S c X) : S (c.num β) (fun p => X p.1) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun _ v hv => hi _ (restNat v) hv.1⟩

theorem S.set (h : S c X) : S (c.set β) (fun p => X p.1) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.succ, fun _ v hv => hi _ (restSet v) hv.1⟩

theorem T.encode (h : T c x) : T c fun a => code (x a) := h

theorem T.add (h : T c f) (k : T c g) : T c fun a => f a + g a := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := k
  refine ⟨.add t u, fun a v hv => ?_⟩
  exact congrArg₂ Nat.add (ht a v hv) (hu a v hv)

theorem T.const (n : ℕ) : T c fun _ => n := by
  induction n with
  | zero => exact ⟨.zero, fun _ _ _ => rfl⟩
  | succ n ih => exact ih.add (g := fun _ => 1) ⟨.one, fun _ _ _ => rfl⟩

theorem T.mul (h : T c f) (k : T c g) : T c fun a => f a * g a := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := k
  refine ⟨.mul t u, fun a v hv => ?_⟩
  exact congrArg₂ Nat.mul (ht a v hv) (hu a v hv)

theorem T.cell (h : T c f) (k : T c g) : T c fun a => Bases.cell (f a) (g a) :=
  ((h.add k).mul (h.add k)).add h

theorem T.pair {z : A → β} (h : T c x) (k : T c z) : T c fun a => (x a, z a) :=
  h.encode.cell k.encode

theorem T.eq (h : T c x) (k : T c y) : D c fun a => x a = y a := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := k
  refine ⟨fun v => t.eval v.1 = u.eval v.1, ⟨.atom (.eq t u), trivial, fun _ => Iff.rfl⟩,
    fun a v hv => ?_⟩
  dsimp only
  rw [ht _ _ hv, hu _ _ hv]
  exact Coded.inj.eq_iff.symm

theorem T.lt (h : T c f) (k : T c g) : D c fun a => f a < g a := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := k
  refine ⟨fun v => t.eval v.1 < u.eval v.1, ⟨.atom (.lt t u), trivial, fun _ => Iff.rfl⟩,
    fun a v hv => ?_⟩
  dsimp only
  rw [ht _ _ hv, hu _ _ hv]
  rfl

theorem T.mem (h : T c x) (k : S c X) : D c fun a => x a ∈ X a := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨i, hi⟩ := k
  refine ⟨fun v => t.eval v.1 ∈ v.2 i, ⟨.atom (.mem t i), trivial, fun _ => Iff.rfl⟩,
    fun a v hv => ?_⟩
  dsimp only
  rw [ht _ _ hv]
  exact hi a v hv _

end Idempotent_Ultrafilters.Constructible
