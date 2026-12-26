module

public import Idempotent_Ultrafilters.InternalUniform

/-!
# Coded finite-height evaluations

A path is a finite list of child indices. A label is a number, interpreted
at a branch by the zero test and at a leaf by a fixed primitive recursive
decoding into a finite list of strings. A table for one tree must satisfy
the local evaluation equations simultaneously at every relevant path.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal

variable {D : Domain} {α : Type} [Primcodable α]

namespace Formula

variable {p q : α → Test}

theorem of_iff (hp : Formula D p) (e : ∀ a X, p a X ↔ q a X) : Formula D q :=
  (show p = q by funext a X; exact propext (e a X)) ▸ hp

theorem disj (hp : Formula D p) (hq : Formula D q) :
    Formula D (fun a X => p a X ∨ q a X) :=
  (hp.neg.conj hq.neg).neg.of_iff fun _ _ => by tauto

theorem imp (hp : Formula D p) (hq : Formula D q) :
    Formula D (fun a X => p a X → q a X) :=
  (hp.conj hq.neg).neg.of_iff fun _ _ => by simp

theorem iff' (hp : Formula D p) (hq : Formula D q) :
    Formula D (fun a X => p a X ↔ q a X) :=
  ((hp.imp hq).conj (hq.imp hp)).of_iff fun _ _ => iff_iff_implies_and_implies.symm

theorem all {p : α × ℕ → Test} (hp : Formula D p) :
    Formula D (fun a X => ∀ i, p (a,i) X) :=
  hp.neg.ex.neg.of_iff fun _ _ => by simp

theorem section_code (H : Comprehension D) {X : Set ℕ} (hX : Coded D (· ∈ X))
    (hp : Formula D p) : Coded D (fun a => p a X) := by
  induction hp with
  | atom h => exact h
  | input h => exact H.map hX h
  | neg _ ih => exact ih.neg
  | conj _ _ ih jh => exact ih.conj jh
  | ex _ ih => exact H.project ih

theorem along (H : Comprehension D) {w : α → Word} (hw : Primrec w) :
    Formula D (fun a X => Along (w a) X) := by
  have c : Coded D (fun z : α × ℕ => z.2 < (w z.1).length) :=
    H.lt Primrec.snd (Primrec.list_length.comp (hw.comp Primrec.fst))
  have d : Coded D (fun z : α × ℕ => (w z.1).getI z.2 = true) :=
    H.eq (Primrec.list_getI.comp (hw.comp Primrec.fst) Primrec.snd) (Primrec.const true)
  exact all ((atom c).imp ((atom d).iff' (input Primrec.snd)))

end Formula

namespace FiniteTree

abbrev Path := List ℕ
abbrev Labels := Path → ℕ
abbrev Table := Path → Prop

def child {β : Type} (C : Path → β) (i : ℕ) : Path → β := fun p => C (i :: p)

def Graph (D : Domain) (C : α → Labels) : Prop :=
  Coded D (fun z : (α × Path) × ℕ => C z.1.1 z.1.2 = z.2)

variable (decode : ℕ → List Word)

def leaf (c : ℕ) (X : Set ℕ) : Prop :=
  ∃ i < (decode c).length, Along ((decode c).getI i) X

def node (c : ℕ) (p : ℕ → Prop) : Prop :=
  (c = 0 ∧ ∃ i, p i) ∨ (¬ c = 0 ∧ ∀ i, p i)

def evaluate : ℕ → Labels → Test
  | 0, C, X => leaf decode (C []) X
  | r+1, C, X => node (C []) (fun i => evaluate r (child C i) X)

def IsEvaluation : ℕ → Labels → Set ℕ → Table → Prop
  | 0, C, X, V => V [] ↔ leaf decode (C []) X
  | r+1, C, X, V =>
      (V [] ↔ node (C []) (fun i => V [i])) ∧
        ∀ i, IsEvaluation r (child C i) X (child V i)

def Holds (D : Domain) (r : ℕ) (C : Labels) (X : Set ℕ) : Prop :=
  ∃ V, Coded D V ∧ IsEvaluation decode r C X V ∧ V []

theorem sound {r : ℕ} {C : Labels} {X : Set ℕ} {V : Table}
    (h : IsEvaluation decode r C X V) : V [] ↔ evaluate decode r C X := by
  induction r generalizing C V with
  | zero => exact h
  | succ r ih =>
    have he (i) : V [i] ↔ evaluate decode r (child C i) X := ih (h.2 i)
    exact h.1.trans (by simp only [node, he, evaluate])

theorem unique {r : ℕ} {C : Labels} {X : Set ℕ} {V W : Table}
    (h : IsEvaluation decode r C X V) (g : IsEvaluation decode r C X W) :
    ∀ t : Path, t.length ≤ r → (V t ↔ W t) := by
  induction r generalizing C V W with
  | zero =>
    intro t ht
    have : t = [] := by simpa using ht
    subst t
    exact h.trans g.symm
  | succ r ih =>
    rintro (_|⟨i,t⟩) ht
    · exact (sound decode h).trans (sound decode g).symm
    · exact ih (h.2 i) (g.2 i) t (Nat.le_of_succ_le_succ ht)

theorem child_graph (H : Comprehension D) {C : α → Labels} (h : Graph D C) :
    Graph D (fun z : α × ℕ => child (C z.1) z.2) := by
  have t : Primrec (fun z : ((α × ℕ) × Path) × ℕ =>
      ((z.1.1.1, z.1.1.2 :: z.1.2),z.2)) :=
    (((Primrec.fst.comp Primrec.fst).comp Primrec.fst).pair
      (Primrec.list_cons.comp ((Primrec.snd.comp Primrec.fst).comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst))).pair Primrec.snd
  exact H.map h t

variable (H : Comprehension D) (hd : Primrec decode)

include H hd

theorem formula {C : α → Labels} (h : Graph D C) (r : ℕ) :
    Formula D (fun a X => evaluate decode r (C a) X) := by
  induction r generalizing α with
  | zero =>
    have c : Coded D (fun z : α × ℕ => C z.1 [] = z.2) :=
      H.map h ((Primrec.fst.pair (Primrec.const [])).pair Primrec.snd)
    have d : Primrec (fun z : (α × ℕ) × ℕ => decode z.1.2) :=
      hd.comp (Primrec.snd.comp Primrec.fst)
    have g := (Formula.atom c).conj (Formula.ex
      ((Formula.atom (H.lt Primrec.snd (Primrec.list_length.comp d))).conj
        (Formula.along H (Primrec.list_getI.comp d Primrec.snd))))
    exact g.ex.of_iff fun _ _ => by simp [evaluate, leaf]
  | succ r ih =>
    have c : Coded D (fun a => C a [] = 0) :=
      H.map h ((Primrec.id.pair (Primrec.const [])).pair (Primrec.const 0))
    have g := ih (child_graph H h)
    exact ((Formula.atom c).conj g.ex).disj ((Formula.atom c.neg).conj g.all)

/-- The family of evaluation tables is coded in the domain even when
there are infinitely many children. -/
theorem tables {C : α → Labels} (h : Graph D C) (r : ℕ)
    {X : Set ℕ} (hx : Coded D (· ∈ X)) :
    ∃ V : α → Table, Coded D (fun z : α × Path => V z.1 z.2) ∧
      ∀ a, IsEvaluation decode r (C a) X (V a) := by
  induction r generalizing α with
  | zero =>
    have g := (formula decode H hd h 0).section_code H hx
    exact ⟨fun a _ => evaluate decode 0 (C a) X,
      H.map (p := fun a => evaluate decode 0 (C a) X) g Primrec.fst, fun _ => Iff.rfl⟩
  | succ r ih =>
    obtain ⟨W, cw, hw⟩ := ih (child_graph H h)
    let V : α → Table := fun a p =>
      if p = [] then evaluate decode (r+1) (C a) X else W (a,p.headI) p.tail
    have c : Coded D (fun z : α × Path => z.2 = []) := H.eq Primrec.snd (Primrec.const [])
    have cg := (formula decode H hd h (r+1)).section_code H hx
    have t : Primrec (fun z : α × Path => ((z.1,z.2.headI),z.2.tail)) :=
      (Primrec.fst.pair (Primrec.list_headI.comp Primrec.snd)).pair
        (Primrec.list_tail.comp Primrec.snd)
    refine ⟨V, c.branch (H.map cg Primrec.fst) (H.map cw t), fun a => ⟨?_, ?_⟩⟩
    · have e (i : ℕ) : V a [i] ↔ evaluate decode r (child (C a) i) X :=
        sound decode (hw (a,i))
      change evaluate decode (r+1) (C a) X ↔ node (C a []) (fun i => V a [i])
      simp only [e, evaluate, node]
    · intro i
      exact hw (a,i)

theorem holds_iff {C : Labels} (h : Coded D (fun z : Path × ℕ => C z.1 = z.2))
    (r : ℕ) {X : Set ℕ} (hx : Coded D (· ∈ X)) :
    Holds decode D r C X ↔ evaluate decode r C X := by
  have cg : Graph D (fun _ : Unit => C) :=
    H.map h ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  obtain ⟨V, cv, hv⟩ := tables decode H hd cg r hx
  exact ⟨fun ⟨_, _, hv, ht⟩ => (sound decode hv).mp ht,
    fun h => ⟨V (), H.map (p := fun z : Unit × Path => V z.1 z.2)
      cv ((Primrec.const ()).pair Primrec.id),
      hv (), (sound decode (hv ())).mpr h⟩⟩

theorem disagreement {U : D.Functional} (hf : D.FreeUF U)
    {C : Labels} (h : Coded D (fun z : Path × ℕ => C z.1 = z.2)) (r : ℕ) :
    ∃ x : D.Real, IsSet x ∧ ¬ (U x = 0 ↔ Holds decode D r C (support x)) := by
  have cg : Graph D (fun _ : Unit => C) :=
    H.map h ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  obtain ⟨x, hs, he⟩ := (formula decode H hd cg r).disagreement H hf ()
  have hx : Coded D (· ∈ support x) := ⟨x, fun _ => Iff.rfl⟩
  exact ⟨x, hs, fun e => he (e.trans (holds_iff decode H hd h r hx))⟩

end FiniteTree

end Idempotent_Ultrafilters.Higher.Internal
