module

public import Idempotent_Ultrafilters.RecursiveSyntax
public import Idempotent_Ultrafilters.CategoryHierarchy

/-!
# Compiling first-order predicates into recursive bounded-height trees

Path 0 is the root and 1 + pair i j reaches path j in subtree i. At a
branch the root entry selects union or intersection. At a leaf the entry
codes a clopen set: a constant, a coordinate test, or its negation.
The compiler produces both polarities at one height and inserts dummy
levels before combining subtrees.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Higher.Tree

def leaf : ℕ → Set ℕ → Prop
  | 0, _ => True
  | 1, _ => False
  | n+2, X => n.unpair.1 ∈ X ↔ n.unpair.2 = 0

def evaluate : ℕ → (ℕ → ℕ) → Set ℕ → Prop
  | 0, C, X => leaf (C 0) X
  | r+1, C, X =>
      let p := fun i => evaluate r (fun j => C (Nat.pair i j + 1)) X
      if C 0 = 0 then ∃ i, p i else ∀ i, p i

theorem layer (r : ℕ) (C : ℕ → ℕ) :
    Cantor.Layer Cantor.FiniteTest r {X | evaluate r C X} := by
  induction r generalizing C with
  | zero =>
    apply Cantor.Layer.base
    rw [show {X | evaluate 0 C X} = {X | leaf (C 0) X} from rfl]
    match C 0 with
    | 0 | 1 => exact ⟨0, fun _ _ _ => Iff.rfl⟩
    | n+2 =>
      exact ⟨n.unpair.1 + 1, fun _ _ h => iff_congr (h _ (Nat.lt_succ_self _)) Iff.rfl⟩
  | succ r ih =>
    let D := fun i => {X | evaluate r (fun j => C (Nat.pair i j + 1)) X}
    by_cases h : C 0 = 0
    · simpa [D, evaluate, h] using
        (Cantor.Layer.sup (D := D) (fun i => ih _))
    · simpa [D, evaluate, h] using
        (Cantor.Layer.inf (D := D) (fun i => ih _))

variable {α β : Type} [Primcodable α] [Primcodable β]

def Compiled (r : ℕ) (p : α → Set ℕ → Prop) : Prop :=
  ∃ C : α → ℕ → ℕ, Primrec₂ C ∧ ∀ a X, evaluate r (C a) X ↔ p a X

namespace Compiled

variable {r s : ℕ} {p q : α → Set ℕ → Prop}

theorem of_iff (hp : Compiled r p) (e : ∀ a X, p a X ↔ q a X) : Compiled r q :=
  (show p = q by funext a X; exact propext (e a X)) ▸ hp

theorem precomp (hp : Compiled r p) {f : β → α} (hf : Primrec f) :
    Compiled r (fun b => p (f b)) := by
  obtain ⟨C, hC, he⟩ := hp
  exact ⟨fun b => C (f b), (hC.comp (hf.comp Primrec.fst) Primrec.snd).to₂, fun b => he _⟩

theorem atom {p : α → Prop} (hp : PrimrecPred p) :
    Compiled 0 (fun a _ => p a) := by
  classical
  refine ⟨fun a _ => if p a then 0 else 1, ?_, ?_⟩
  · exact (Primrec.ite (hp.comp Primrec.fst) (Primrec.const 0) (Primrec.const 1)).to₂
  · intro a X
    by_cases h : p a <;> simp [h, evaluate, leaf]

theorem coord {t : α → ℕ} (ht : Primrec t) (k : ℕ) :
    Compiled 0 (fun a X => t a ∈ X ↔ k = 0) := by
  have pair : Primrec (fun a => Nat.pair (t a) k) :=
    Primrec.encode_iff.mpr (ht.pair (Primrec.const k))
  refine ⟨fun a _ => Nat.pair (t a) k + 2,
    (Primrec.nat_add.comp (pair.comp Primrec.fst) (Primrec.const 2)).to₂, ?_⟩
  intro a X
  simp [evaluate, leaf]

def branch (k : ℕ) (C : α × ℕ → ℕ → ℕ) (a : α) (w : ℕ) :=
  if w = 0 then k else C (a, (w-1).unpair.1) (w-1).unpair.2

theorem branch_primrec (k : ℕ) {C : α × ℕ → ℕ → ℕ} (hC : Primrec₂ C) :
    Primrec₂ (branch k C) := by
  have hu : Primrec (fun p : α × ℕ => (p.2-1).unpair) :=
    Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const k)
    (hC.comp (Primrec.fst.pair (Primrec.fst.comp hu)) (Primrec.snd.comp hu))).to₂

theorem ex {p : α × ℕ → Set ℕ → Prop} (hp : Compiled r p) :
    Compiled (r+1) (fun a X => ∃ n, p (a,n) X) := by
  obtain ⟨C, hC, he⟩ := hp
  refine ⟨branch 0 C, branch_primrec _ hC, ?_⟩
  intro a X
  simp [evaluate, branch, he]

theorem all {p : α × ℕ → Set ℕ → Prop} (hp : Compiled r p) :
    Compiled (r+1) (fun a X => ∀ n, p (a,n) X) := by
  obtain ⟨C, hC, he⟩ := hp
  refine ⟨branch 1 C, branch_primrec _ hC, ?_⟩
  intro a X
  simp [evaluate, branch, he]

theorem pad (hp : Compiled r p) (h : r ≤ s) : Compiled s p := by
  induction h with
  | refl => exact hp
  | step _ ih =>
    have e : Compiled _ (fun a : α × ℕ => p a.1) := ih.precomp Primrec.fst
    exact e.ex.of_iff fun _ _ => by simp

theorem cases (hp : Compiled r p) (hq : Compiled r q) :
    Compiled r (fun a : α × ℕ => if a.2 = 0 then p a.1 else q a.1) := by
  obtain ⟨C, hC, he⟩ := hp
  obtain ⟨D, hD, hd⟩ := hq
  refine ⟨fun a w => if a.2 = 0 then C a.1 w else D a.1 w, ?_, ?_⟩
  · exact (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
      (hC.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (hD.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
  · intro a X
    by_cases h : a.2 = 0 <;> simp [h, he, hd]

theorem conj (hp : Compiled r p) (hq : Compiled s q) :
    Compiled (max r s + 1) (fun a X => p a X ∧ q a X) := by
  refine ((hp.pad (le_max_left _ _)).cases (hq.pad (le_max_right _ _))).all.of_iff ?_
  intro a X
  constructor
  · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨h, g⟩ n
    dsimp
    split <;> assumption

theorem disj (hp : Compiled r p) (hq : Compiled s q) :
    Compiled (max r s + 1) (fun a X => p a X ∨ q a X) := by
  refine ((hp.pad (le_max_left _ _)).cases (hq.pad (le_max_right _ _))).ex.of_iff ?_
  intro a X
  constructor
  · rintro ⟨n, hn⟩
    dsimp at hn
    split at hn
    · exact .inl hn
    · exact .inr hn
  · rintro (h|g)
    · exact ⟨0, h⟩
    · exact ⟨1, g⟩

end Compiled

theorem compile {p : α → Set ℕ → Prop} (hp : Arithmetic p) :
    ∃ r, Compiled r p ∧ Compiled r (fun a X => ¬ p a X) := by
  induction hp with
  | atom h => exact ⟨0, .atom h, .atom h.not⟩
  | input h =>
    exact ⟨0, (Compiled.coord h 0).of_iff (fun _ _ => by simp),
      (Compiled.coord h 1).of_iff (fun _ _ => by simp)⟩
  | neg _ ih =>
    obtain ⟨r, h, g⟩ := ih
    exact ⟨r, g, h.of_iff (fun _ _ => not_not.symm)⟩
  | conj _ _ ih jh =>
    obtain ⟨r, hp, hn⟩ := ih
    obtain ⟨s, hq, hm⟩ := jh
    exact ⟨_, hp.conj hq, (hn.disj hm).of_iff (fun _ _ => by tauto)⟩
  | ex _ ih =>
    obtain ⟨r, hp, hn⟩ := ih
    exact ⟨_, hp.ex, hn.all.of_iff (fun _ _ => by simp)⟩

theorem recursiveUF_code :
    ∃ (r : ℕ) (C : ℕ → ℕ), Primrec C ∧
      ∀ f : recursiveReals.Real, recursiveUF f = 0 ↔ evaluate r C (zeros f.val) := by
  obtain ⟨r, ⟨C, hC, he⟩, _⟩ := compile Arithmetic.accepts
  exact ⟨r, C (), hC.comp (Primrec.const ()) Primrec.id,
    fun f => (recursiveUF_iff f).trans (he () _).symm⟩

theorem no_global_code {U : Ultrafilter ℕ} (h : Free U) (r : ℕ) (C : ℕ → ℕ) :
    ¬ ∀ X : Set ℕ, X ∈ U ↔ evaluate r C X := by
  intro he
  have e : Cantor.large U = {X | evaluate r C X} := by ext; exact he _
  exact Cantor.not_arithmetic h ⟨r, e.symm ▸ layer r C⟩

end Idempotent_Ultrafilters.Higher.Tree
