module

public import Idempotent_Ultrafilters.Search
public import Mathlib.Data.List.GetD

/-!
# Uniform codes on restricted standard-number domains

A coded relation has one real for its entire graph, including all free
indices. Closure under primitive substitutions and projection is imposed
on these whole graphs. In particular existence of a separate real for
each section is not used as a substitute for uniform closure.
-/

@[expose] public section

open Encodable

namespace Idempotent_Ultrafilters.Higher

variable {D : Domain} {α β : Type} [Primcodable α] [Primcodable β]

def Coded (D : Domain) (p : α → Prop) : Prop :=
  ∃ f : D.Real, ∀ a, f.val (encode a) = 0 ↔ p a

/-- Closure conditions on the represented relations, with standard numbers.
Products and finite lists are represented by their fixed primitive recursive
encodings. -/
structure Comprehension (D : Domain) : Prop where
  atom : ∀ {α : Type} [Primcodable α] {p : α → Prop}, PrimrecPred p → Coded D p
  map : ∀ {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β},
    Coded D p → Primrec f → Coded D (fun a => p (f a))
  project : ∀ {α β : Type} [Primcodable α] [Primcodable β] {p : α × β → Prop},
    Coded D p → Coded D (fun a => ∃ b, p (a,b))

namespace Coded

variable {p q : α → Prop}

theorem of_iff (h : Coded D p) (he : ∀ a, p a ↔ q a) : Coded D q :=
  (show p = q by funext a; exact propext (he a)) ▸ h

theorem neg (h : Coded D p) : Coded D (fun a => ¬ p a) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨D.bar f, fun a => ?_⟩
  simp only [← hf]
  change 1 - f.val (encode a) = 0 ↔ ¬ f.val (encode a) = 0
  omega

theorem conj (h : Coded D p) (g : Coded D q) : Coded D (fun a => p a ∧ q a) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨w, hw⟩ := g
  refine ⟨D.cap f w, fun a => ?_⟩
  simp only [← hf, ← hw]
  change max (f.val (encode a)) (w.val (encode a)) = 0 ↔ _
  omega

theorem disj (h : Coded D p) (g : Coded D q) : Coded D (fun a => p a ∨ q a) :=
  (h.neg.conj g.neg).neg.of_iff fun _ => by tauto

theorem imp (h : Coded D p) (g : Coded D q) : Coded D (fun a => p a → q a) :=
  (h.conj g.neg).neg.of_iff fun _ => by simp

theorem iff' (h : Coded D p) (g : Coded D q) : Coded D (fun a => p a ↔ q a) :=
  ((h.imp g).conj (g.imp h)).of_iff fun _ => iff_iff_implies_and_implies.symm

end Coded

namespace Comprehension

variable (H : Comprehension D)

include H

theorem all {p : α × β → Prop} (h : Coded D p) : Coded D (fun a => ∀ b, p (a,b)) :=
  (H.project h.neg).neg.of_iff fun _ => by simp

theorem eq {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Coded D (fun a => f a = g a) := H.atom (Primrec.eq.comp hf hg)

theorem lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Coded D (fun a => f a < g a) := H.atom (Primrec.nat_lt.comp hf hg)

theorem le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Coded D (fun a => f a ≤ g a) := H.atom (Primrec.nat_le.comp hf hg)

theorem least {p : α × β → Prop} (hp : Coded D p) (ht : ∀ a, ∃ b, p (a,b)) :
    ∃ f : α → β, (∀ a, p (a,f a)) ∧ Coded D (fun z : α × β => f z.1 = z.2) := by
  classical
  have h (a : α) : ∃ n, ∃ b, p (a,b) ∧ encode b = n := by
    obtain ⟨b, hb⟩ := ht a
    exact ⟨_, b, hb, rfl⟩
  choose f hf hmin using fun a => Nat.find_spec (h a)
  refine ⟨f, hf, ?_⟩
  have hm (a : α) (b : β) (hb : p (a,b)) : encode (f a) ≤ encode b := by
    rw [hmin a]
    exact Nat.find_min' (h a) ⟨b, hb, rfl⟩
  have hc : Coded D (fun z : (α × β) × β => p (z.1.1,z.2)) :=
    H.map hp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hk : Coded D (fun z : (α × β) × β => encode z.1.2 ≤ encode z.2) :=
    H.le (Primrec.encode_iff.mpr (Primrec.snd.comp Primrec.fst))
      (Primrec.encode_iff.mpr Primrec.snd)
  refine (hp.conj (H.all (hc.imp hk))).of_iff ?_
  rintro ⟨a,b⟩
  constructor
  · rintro ⟨hb, hl⟩
    exact encode_injective (le_antisymm (hm a b hb) (hl (f a) (hf a)))
  · intro e
    change f a = b at e
    subst b
    exact ⟨hf a, hm a⟩

/-- Recursion with a coded graph for the step. A finite history, not an
infinitary choice function, supplies the witness for each output. -/
theorem iterate [Inhabited β] (z : β) (f : ℕ × β → β)
    (hf : Coded D (fun a : (ℕ × β) × β => f a.1 = a.2)) :
    ∃ u : ℕ → β, u 0 = z ∧ (∀ n, u (n+1) = f (n,u n)) ∧
      Coded D (fun a : ℕ × β => u a.1 = a.2) := by
  let u : ℕ → β := Nat.rec z (fun n b => f (n,b))
  refine ⟨u, rfl, fun _ => rfl, ?_⟩
  let R := fun a : (ℕ × β) × List β =>
    a.2.getI 0 = z ∧ a.2.getI a.1.1 = a.1.2 ∧
      ∀ i < a.1.1, f (i,a.2.getI i) = a.2.getI (i+1)
  have graph : Coded D R := by
    have gs : Primrec (fun a : ((ℕ × β) × List β) × ℕ => a.1.2.getI a.2) :=
      Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have gt : Primrec (fun a : ((ℕ × β) × List β) × ℕ => a.1.2.getI (a.2+1)) :=
      Primrec.list_getI.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
    exact (H.eq (Primrec.list_getI.comp Primrec.snd (Primrec.const 0)) (Primrec.const z)).conj
      ((H.eq (Primrec.list_getI.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)).conj
        (H.all ((H.lt Primrec.snd ((Primrec.fst.comp Primrec.fst).comp Primrec.fst)).imp
          (H.map hf ((Primrec.snd.pair gs).pair gt)))))
  refine (H.project graph).of_iff ?_
  rintro ⟨n,b⟩
  constructor
  · rintro ⟨l, h0, hn, hs⟩
    have he (i : ℕ) (hi : i ≤ n) : u i = l.getI i := by
      induction i with
      | zero => exact h0.symm
      | succ i ih =>
        change f (i,u i) = _
        rw [ih (Nat.le_of_succ_le hi)]
        exact hs i hi
    exact (he n le_rfl).trans hn
  · intro e
    let l := List.ofFn (fun i : Fin (n+1) => u i)
    have hg (i : ℕ) (hi : i ≤ n) : l.getI i = u i := by
      have hlen : i < l.length := by simp [l]; omega
      rw [List.getI_eq_getElem l hlen]
      simp only [l, List.getElem_ofFn]
    refine ⟨l, hg 0 (Nat.zero_le _), (hg n le_rfl).trans e, ?_⟩
    intro i hi
    change i < n at hi
    rw [hg _ (Nat.le_of_lt hi), hg _ hi]

end Comprehension

end Idempotent_Ultrafilters.Higher
