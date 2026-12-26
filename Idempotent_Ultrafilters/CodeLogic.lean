module

public import Idempotent_Ultrafilters.CodeTerms

/-! # Quantification over represented sorts and arbitrary predicates -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible

open Mixed Bases

variable {A α β : Type} [Coded α] [Coded β] {c : Ctx A}
  {x y : A → α} {f g : A → ℕ} {X : A → Set α} {P Q : A → Prop}

theorem D.congr (h : D c P) (e : ∀ a, Q a ↔ P a) : D c Q :=
  (show Q = P from funext fun a => propext (e a)).symm ▸ h

theorem D.neg (h : D c P) : D c fun a => ¬ P a := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,hp.neg,fun a v hv => not_congr (e a v hv)⟩

theorem D.conj (h : D c P) (g : D c Q) : D c fun a => P a ∧ Q a := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := g
  exact ⟨_,hp.conj hq,fun a v hv => and_congr (e a v hv) (d a v hv)⟩

theorem D.disj (h : D c P) (g : D c Q) : D c fun a => P a ∨ Q a := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := g
  exact ⟨_,hp.disj hq,fun a v hv => or_congr (e a v hv) (d a v hv)⟩

theorem D.imp (h : D c P) (g : D c Q) : D c fun a => P a → Q a := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := g
  exact ⟨_,hp.imp hq,fun a v hv => imp_congr (e a v hv) (d a v hv)⟩

theorem D.iff (h : D c P) (g : D c Q) : D c fun a => P a ↔ Q a := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,d⟩ := g
  exact ⟨_,hp.iff hq,fun a v hv => iff_congr (e a v hv) (d a v hv)⟩

instance : Sorted ℕ where
  test h := (h.eq h).congr fun _ => ⟨fun _ => rfl, fun _ => ⟨_, rfl⟩⟩

theorem D.ex [Sorted α] {P : A → α → Prop}
    (h : D (c.num α) fun a => P a.1 a.2) : D c fun a => ∃ x, P a x := by
  obtain ⟨q,hq,e⟩ := h
  obtain ⟨r,hr,f⟩ := Sorted.test (β := α) (T.var (c := c) (α := ℕ))
  refine ⟨_, PlainRelation.exNat (A := fun v i =>
    r (push i v.1, v.2) ∧ q (push i v.1, v.2)) ?_, fun a v hv => ?_⟩
  · apply (hr.conj hq).congr
    intro v
    have h0 : push (v.1 0) (restNat v).1 = v.1 := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [h0]
    rfl
  · constructor
    · rintro ⟨x,hx⟩
      exact ⟨code x, (f (a,code x) (push (code x) v.1,v.2) ⟨hv,rfl⟩).mp ⟨x,rfl⟩, (e (a,x) (push (code x) v.1,v.2) ⟨hv,rfl⟩).mp hx⟩
    · rintro ⟨k,hk,hx⟩
      obtain ⟨x,rfl⟩ := (f (a,k) (push k v.1,v.2) ⟨hv,rfl⟩).mpr hk
      exact ⟨x,(e (a,x) (push (code x) v.1,v.2) ⟨hv,rfl⟩).mpr hx⟩

theorem D.exSet {P : A → Set α → Prop}
    (h : D (c.set α) fun a => P a.1 a.2) : D c fun a => ∃ X, P a X := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨_, PlainRelation.exSet (A := fun v s => q (v.1,push s v.2)) ?_, fun a v hv => ?_⟩
  · apply hq.congr
    intro v
    have h0 : push (v.2 0) (restSet v).2 = v.2 := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [h0]
    rfl
  · constructor
    · rintro ⟨X,hx⟩
      refine ⟨code '' X, (e (a,X) (v.1,push (code '' X) v.2) ⟨hv,?_⟩).mp hx⟩
      intro x
      change x ∈ X ↔ code x ∈ code '' X
      exact ⟨fun h => ⟨x,h,rfl⟩, fun ⟨_,h,he⟩ => Coded.inj he ▸ h⟩
    · rintro ⟨s,hs⟩
      exact ⟨{x | code x ∈ s},(e (a,{x | code x ∈ s}) (v.1,push s v.2)
        ⟨hv,fun _ => Iff.rfl⟩).mpr hs⟩

theorem D.all [Sorted α] {P : A → α → Prop}
    (h : D (c.num α) fun a => P a.1 a.2) : D c fun a => ∀ x, P a x :=
  (D.ex (P := fun a x => ¬ P a x) h.neg).neg.congr fun _ => by simp

theorem D.allSet {P : A → Set α → Prop}
    (h : D (c.set α) fun a => P a.1 a.2) : D c fun a => ∀ X, P a X :=
  (D.exSet (P := fun a X => ¬ P a X) h.neg).neg.congr fun _ => by simp

instance [Sorted α] [Sorted β] : Sorted (α × β) where
  test := by
    intro B d x hx
    have h : D d fun a => ∃ u : α, ∃ v : β, code (u,v) = x a := by
      apply D.ex
      apply D.ex
      exact (T.var.num.pair T.var).encode.eq hx.num.num
    exact h.congr fun _ => by simp [Set.mem_range]

end Idempotent_Ultrafilters.Constructible
