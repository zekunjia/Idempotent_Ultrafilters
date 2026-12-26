module

public import Idempotent_Ultrafilters.InternalBaire
public import Idempotent_Ultrafilters.RecursiveSyntax

/-!
# Uniform internal Baire approximation for arithmetic predicates

The parameter at each node can contain numbers or finite tuples. A
quantifier requires one code for every assignment simultaneously. The
atom rule additionally permits any numerical relation with a graph in
the chosen domain; this includes calls to fixed real parameters.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher

variable {α β : Type} [Primcodable α] [Primcodable β] {D : Domain}

theorem Coded.branch {p q r : α → Prop} [DecidablePred p]
    (h : Coded D p) (g : Coded D q) (l : Coded D r) :
    Coded D (fun a => if p a then q a else r a) := by
  refine ((h.conj g).disj (h.neg.conj l)).of_iff fun a => ?_
  by_cases e : p a <;> simp [e]

theorem Comprehension.trivial (H : Comprehension D) :
    Coded D (fun _ : α => True) :=
  (H.eq (Primrec.const (0 : ℕ)) (Primrec.const 0)).of_iff fun _ => by simp

namespace Internal

namespace Uniform

variable {p q : α → Test}

theorem of_iff (hp : Uniform D p) (e : ∀ a X, p a X ↔ q a X) : Uniform D q :=
  (show p = q by funext a X; exact propext (e a X)) ▸ hp

theorem swap (hp : Uniform D p) : Uniform D (fun a X => ¬ p a X) := by
  obtain ⟨K, cp, cn, cr, h⟩ := hp
  exact ⟨fun a => (K a).swap, cn, cp, cr, fun a => (h a).swap⟩

variable (H : Comprehension D)

include H

theorem atom {p : α → Prop} (hp : Coded D p) : Uniform D (fun a _ => p a) := by
  have g := H.map hp (Primrec.fst (β := Word))
  exact ⟨fun a => Scheme.atom (p a), g, g.neg, H.trivial, fun a => Valid.atom _⟩

theorem bit {t : α → ℕ} (ht : Primrec t) : Uniform D (fun a X => t a ∈ X) := by
  have h : Coded D (fun z : α × Word => t z.1 < z.2.length) :=
    H.lt (ht.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have g : Coded D (fun z : α × Word => z.2.getI (t z.1) = true) :=
    H.eq (Primrec.list_getI.comp Primrec.snd (ht.comp Primrec.fst)) (Primrec.const true)
  exact ⟨fun a => .bit (t a), h.conj g, h.conj g.neg, H.trivial, fun _ => Valid.bit _⟩

theorem precomp (hp : Uniform D p) {f : β → α} (hf : Primrec f) :
    Uniform D (fun b => p (f b)) := by
  obtain ⟨K, cp, cn, cr, h⟩ := hp
  have h' : Primrec (fun z : β × Word => (f z.1, z.2)) :=
    (hf.comp Primrec.fst).pair Primrec.snd
  exact ⟨fun b => K (f b), H.map cp h', H.map cn h',
    H.map cr (((hf.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.fst)).pair Primrec.snd), fun _ => h _⟩

theorem select {c : α → Prop} [DecidablePred c] (hc : Coded D c)
    (hp : Uniform D p) (hq : Uniform D q) :
    Uniform D (fun a => if c a then p a else q a) := by
  obtain ⟨K, cp, cn, cr, h⟩ := hp
  obtain ⟨L, dp, dn, dr, g⟩ := hq
  have t : Coded D (fun z : α × Word => c z.1) := H.map hc Primrec.fst
  have s : Coded D (fun z : (α × ℕ) × Word => c z.1.1) :=
    H.map hc (Primrec.fst.comp Primrec.fst)
  refine ⟨fun a => if c a then K a else L a, ?_, ?_, ?_, ?_⟩
  · exact (t.branch cp dp).of_iff fun z => by by_cases e : c z.1 <;> simp [e]
  · exact (t.branch cn dn).of_iff fun z => by by_cases e : c z.1 <;> simp [e]
  · exact (s.branch cr dr).of_iff fun z => by by_cases e : c z.1.1 <;> simp [e]
  · intro a
    by_cases e : c a
    · simpa only [e, ite_true] using h a
    · simpa only [e, ite_false] using g a

theorem ex {p : α × ℕ → Test} (hp : Uniform D p) :
    Uniform D (fun a X => ∃ i, p (a,i) X) := by
  obtain ⟨K, cp, cn, cr, h⟩ := hp
  let F := fun a i => K (a,i)
  refine ⟨fun a => Scheme.union (F a), ?_, ?_, ?_, fun a => Valid.union (fun i => h (a,i))⟩
  · have c : Coded D (fun z : (α × Word) × ℕ => (K (z.1.1,z.2)).pos z.1.2) :=
      H.map cp (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
        (Primrec.snd.comp Primrec.fst))
    exact H.project c
  · have c : Coded D (fun z : ((α × Word) × Word) × ℕ => (K (z.1.1.1,z.2)).pos z.1.2) :=
      H.map cp ((((Primrec.fst.comp Primrec.fst).comp Primrec.fst).pair Primrec.snd).pair
        (Primrec.snd.comp Primrec.fst))
    exact H.all ((coded_ext H (Primrec.snd.comp Primrec.fst) Primrec.snd).imp (H.all c.neg))
  · have hu : Primrec (fun z : (α × ℕ) × Word => z.1.2.unpair) :=
      Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)
    have fa : Primrec (fun z : (α × ℕ) × Word => (z.1.1,z.1.2.unpair.1)) :=
      (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp hu)
    have fb := Primrec.snd.comp hu
    have cg := H.map (cp.disj cn) (fa.pair Primrec.snd)
    have ch := H.map cr ((fa.pair (Primrec.pred.comp fb)).pair Primrec.snd)
    refine ((H.eq fb (Primrec.const 0)).branch cg ch).of_iff ?_
    intro z
    change (if z.1.2.unpair.2 = 0 then (K (z.1.1,z.1.2.unpair.1)).decide z.2
      else (K (z.1.1,z.1.2.unpair.1)).req z.1.2.unpair.2.pred z.2) ↔
      (K (z.1.1,z.1.2.unpair.1)).side z.1.2.unpair.2 z.2
    cases z.1.2.unpair.2 <;> simp [Scheme.side]

theorem disj (hp : Uniform D p) (hq : Uniform D q) :
    Uniform D (fun a X => p a X ∨ q a X) := by
  have t : Coded D (fun z : α × ℕ => z.2 = 0) := H.eq Primrec.snd (Primrec.const 0)
  have c := select H t (precomp H hp Primrec.fst) (precomp H hq Primrec.fst)
  refine (ex H c).of_iff ?_
  intro a X
  constructor
  · rintro ⟨i, hi⟩
    dsimp at hi
    split at hi
    · exact .inl hi
    · exact .inr hi
  · rintro (h|g)
    · exact ⟨0, h⟩
    · exact ⟨1, g⟩

theorem conj (hp : Uniform D p) (hq : Uniform D q) :
    Uniform D (fun a X => p a X ∧ q a X) :=
  (disj H hp.swap hq.swap).swap.of_iff fun _ _ => by tauto

theorem all {p : α × ℕ → Test} (hp : Uniform D p) :
    Uniform D (fun a X => ∀ i, p (a,i) X) :=
  (ex H hp.swap).swap.of_iff fun _ _ => by simp

end Uniform

/-- Numerical atoms may use arbitrary fixed parameters from the domain,
as long as their assignment tables are coded there. -/
inductive Formula (D : Domain) :
    {α : Type} → [Primcodable α] → (α → Test) → Prop where
  | atom {α : Type} [Primcodable α] {p : α → Prop} (hp : Coded D p) :
      Formula D (fun a _ => p a)
  | input {α : Type} [Primcodable α] {t : α → ℕ} (ht : Primrec t) :
      Formula D (fun a X => t a ∈ X)
  | neg {α : Type} [Primcodable α] {p : α → Test} (hp : Formula D p) :
      Formula D (fun a X => ¬ p a X)
  | conj {α : Type} [Primcodable α] {p q : α → Test}
      (hp : Formula D p) (hq : Formula D q) : Formula D (fun a X => p a X ∧ q a X)
  | ex {α : Type} [Primcodable α] {p : α × ℕ → Test} (hp : Formula D p) :
      Formula D (fun a X => ∃ n, p (a,n) X)

theorem Formula.uniform (H : Comprehension D) {p : α → Test} (hp : Formula D p) :
    Uniform D p := by
  induction hp with
  | atom h => exact .atom H h
  | input h => exact .bit H h
  | neg _ ih => exact ih.swap
  | conj _ _ ih jh => exact .conj H ih jh
  | ex _ ih => exact .ex H ih

theorem Formula.disagreement (H : Comprehension D) {U : D.Functional} (hf : D.FreeUF U)
    {p : α → Test} (hp : Formula D p) (a : α) :
    ∃ x : D.Real, IsSet x ∧ ¬ (U x = 0 ↔ p a (support x)) :=
  Internal.disagreement H hf (hp.uniform H) a

theorem of_arithmetic (H : Comprehension D) {p : α → Test} (hp : Arithmetic p) :
    Formula D p := by
  induction hp with
  | atom h => exact .atom (H.atom h)
  | input h => exact .input h
  | neg _ ih => exact .neg ih
  | conj _ _ ih jh => exact .conj ih jh
  | ex _ ih => exact .ex ih

theorem recursiveReals_not_closed : ¬ Comprehension recursiveReals := by
  intro H
  obtain ⟨x, _, hx⟩ :=
    (of_arithmetic H Arithmetic.accepts).disagreement H recursiveUF_free ()
  exact hx (recursiveUF_iff x)

end Internal

end Idempotent_Ultrafilters.Higher
