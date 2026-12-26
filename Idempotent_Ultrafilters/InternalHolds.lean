module

public import Idempotent_Ultrafilters.InternalTruth

/-!
# Internal satisfaction disagreement without assuming truth sets

If all joins with a fixed base have truth sets, a single existential
formula supplies closure under numerical projection. If one join lacks
a truth set, the complementary join lacks one too: a primitive recursive
transformation interchanges the two readings of the input columns.
-/

@[expose] public section

open Encodable Set

namespace Idempotent_Ultrafilters.Higher.Internal.Truth

variable {D : Domain} {B : Rel} {X : Set ℕ}

/-- No projection closure is assumed here. -/
structure Primitive (D : Domain) : Prop where
  atom : ∀ {α : Type} [Primcodable α] {p : α → Prop}, PrimrecPred p → Coded D p
  map : ∀ {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β},
    Coded D p → Primrec f → Coded D (fun a => p (f a))

def join (B : Rel) (X : Set ℕ) : Rel := fun n =>
  if n.unpair.1 = 0 then B n.unpair.2 else n.unpair.2 ∈ X

theorem switch_join (B : Rel) (X : Set ℕ) : switch (join B X) = join B Xᶜ := by
  funext n
  by_cases h : n.unpair.1 = 0 <;> simp [switch, join, h]

def Holds (D : Domain) (B : Rel) (p : Expr) (n : ℕ) (X : Set ℕ) : Prop :=
  ∃ T, Coded D T ∧ Sat (join B X) T ∧ T (p.code,n)

theorem holds_iff (h : HasTruth D (join B X)) (p : Expr) (n : ℕ) :
    Holds D B p n X ↔ p.eval (join B X) (join B X) n := by
  obtain ⟨T, cT, hT⟩ := h
  exact ⟨fun ⟨_, _, g, e⟩ => (g.sound _ _).mp e,
    fun e => ⟨T, cT, hT, (hT.sound _ _).mpr e⟩⟩

namespace Expr

def flip : Expr → Expr
  | .probe t | .prev t => .switched t
  | .switched t => .probe t
  | .neg p => .neg p.flip
  | .conj p q => .conj p.flip q.flip
  | .ex p => .ex p.flip
  | .atArg t p => .atArg t p.flip
  | p => p

def token (z : ℕ × ℕ) : ℕ × ℕ :=
  (if z.1 = 2 then 3 else if z.1 = 3 then 2 else if z.1 = 4 then 3 else z.1, z.2)

theorem token_primrec : Primrec token :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 2)) (Primrec.const 3)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 3)) (Primrec.const 2)
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 4))
        (Primrec.const 3) Primrec.fst))).pair Primrec.snd

theorem flip_code (p : Expr) : p.code.map token = p.flip.code := by
  induction p <;> simp_all [code, flip, token]

theorem flip_eval (p : Expr) (n : ℕ) :
    p.flip.eval B B n ↔ p.eval (switch B) (switch B) n := by
  induction p generalizing n <;> simp_all [flip, eval, switch_twice]

end Expr

theorem switch_truth (H : Primitive D) (h : HasTruth D B) : HasTruth D (switch B) := by
  obtain ⟨T, cT, hT⟩ := h
  have g : Primrec (fun z : Program × ℕ => (z.1.map Expr.token,z.2)) :=
    (Primrec.list_map (g := fun _ x => Expr.token x) Primrec.fst
      (Expr.token_primrec.comp Primrec.snd).to₂).pair Primrec.snd
  refine ⟨_, H.map cT g, sat_of_sound ?_⟩
  intro p n
  change T (p.code.map Expr.token,n) ↔ _
  rw [p.flip_code]
  exact (hT.sound _ _).trans (p.flip_eval _)

/-- Projection closure follows from availability of truth sets for the
joins with one fixed base. An encoding-range guard prevents spurious
witnesses when not every number codes an element of the quantified sort. -/
theorem comprehension (H : Primitive D)
    (h : ∀ X : Set ℕ, Coded D (· ∈ X) → HasTruth D (join B X)) :
    Comprehension D := by
  refine ⟨H.atom, H.map, ?_⟩
  intro α β _ _ p hp
  obtain ⟨f, hf⟩ := hp
  let X := {m : ℕ | f.val m = 0 ∧ m.unpair.2 ∈ Set.range (encode : β → ℕ)}
  have hx : Coded D (· ∈ X) := by
    have c : Coded D (fun m : ℕ => f.val m = 0) := ⟨f, fun _ => Iff.rfl⟩
    exact c.conj (H.atom (Primcodable.mem_range_encode.comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨T, cT, hT⟩ := h X hx
  let e := Expr.ex (.probe (.pair (.num 1) .arg))
  have g : Primrec (fun a : α => (e.code,encode a)) :=
    (Primrec.const _).pair (Primrec.encode_iff.mpr Primrec.id)
  refine (H.map cT g).of_iff fun a => ?_
  refine (hT.sound e (encode a)).trans ?_
  simp only [e, Expr.eval, Term.val, join, Nat.unpair_pair, X, mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm⟩
    change f.val (Nat.pair (encode a) m) = 0 ∧ m ∈ Set.range (encode : β → ℕ) at hm
    obtain ⟨hm, b, rfl⟩ := hm
    exact ⟨b, (hf (a,b)).mp hm⟩
  · rintro ⟨b,hb⟩
    exact ⟨encode b, (hf (a,b)).mpr hb, b, rfl⟩

theorem comprehension_of_truth (H : Primitive D) (h : TruthSets D) :
    Comprehension D := by
  refine comprehension (B := fun _ => False) H ?_
  intro X hx
  apply h
  have c : Coded D (fun n : ℕ => n.unpair.1 = 0) :=
    H.atom (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
  have d : Coded D (fun n : ℕ => n.unpair.2 ∈ X) :=
    H.map hx (Primrec.snd.comp Primrec.unpair)
  exact (c.neg.conj d).of_iff fun n => by by_cases e : n.unpair.1 = 0 <;> simp [join, e]

theorem uniform_probe (H : Comprehension D) (hb : Coded D B) (t : Term) :
    Uniform D (fun n X => join B X (t.val n)) := by
  have f := Primrec.unpair.comp t.primrec
  have l := Primrec.fst.comp f
  have r := Primrec.snd.comp f
  have c := H.eq l (Primrec.const 0)
  have g := Uniform.select H c (Uniform.atom H (H.map hb r)) (Uniform.bit H r)
  exact g.of_iff fun n X => by by_cases e : (t.val n).unpair.1 = 0 <;> simp [join, e]

theorem uniform_switched (H : Comprehension D) (hb : Coded D B) (t : Term) :
    Uniform D (fun n X => switch (join B X) (t.val n)) := by
  have c := H.eq (Primrec.fst.comp (Primrec.unpair.comp t.primrec)) (Primrec.const 0)
  have g := uniform_probe H hb t
  exact (Uniform.select H c g g.swap).of_iff fun n X => by
    by_cases e : (t.val n).unpair.1 = 0 <;> simp [switch, e]

theorem uniform (H : Comprehension D) (hb : Coded D B) (p : Expr) :
    Uniform D (fun n X => p.eval (join B X) (join B X) n) := by
  induction p with
  | eq t u => exact .atom H (H.eq t.primrec u.primrec)
  | lt t u => exact .atom H (H.lt t.primrec u.primrec)
  | probe t | prev t => exact uniform_probe H hb t
  | switched t => exact uniform_switched H hb t
  | neg p ih => exact ih.swap
  | conj p q ih jh => exact .conj H ih jh
  | ex p ih =>
    have h : Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
      Primrec.encode_iff.mpr (Primrec.fst.pair Primrec.snd)
    exact .ex H (.precomp H ih h)
  | atArg t p ih => exact .precomp H ih t.primrec

/-- A bit-valued disagreement exists without assuming truth sets for all
parameters. The proof uses standard assignments and well-founded formulas. -/
theorem disagreement (H : Primitive D) {U : D.Functional} (hf : D.FreeUF U)
    (hb : Coded D B) (p : Expr) (n : ℕ) :
    ∃ x : D.Real, IsSet x ∧ ¬ (U x = 0 ↔ Holds D B p n (support x)) := by
  by_cases h : ∀ X : Set ℕ, Coded D (· ∈ X) → HasTruth D (join B X)
  · have G := comprehension H h
    obtain ⟨x, hs, he⟩ := Internal.disagreement G hf (uniform G hb p) n
    have hx : Coded D (· ∈ support x) := ⟨x, fun _ => Iff.rfl⟩
    exact ⟨x, hs, fun e => he (e.trans (holds_iff (h _ hx) p n))⟩
  · push Not at h
    obtain ⟨X, cX, hX⟩ := h
    have hc : ¬ HasTruth D (join B Xᶜ) := by
      intro g
      have ht := switch_truth H g
      rw [switch_join, compl_compl] at ht
      exact hX ht
    obtain ⟨x, sx, ex⟩ := realize cX
    obtain ⟨y, sy, ey⟩ := realize (X := Xᶜ) cX.neg
    have ho : U x = 0 ↔ ¬ U y = 0 := by
      apply opposite hf x y 0
      intro i _
      change i ∈ support x ↔ i ∉ support y
      rw [ex, ey]
      simp
    by_cases u : U y = 0
    · refine ⟨y, sy, fun e => ?_⟩
      obtain ⟨T, cT, hT, _⟩ := e.mp u
      rw [ey] at hT
      exact hc ⟨T,cT,hT⟩
    · refine ⟨x, sx, fun e => ?_⟩
      obtain ⟨T, cT, hT, _⟩ := e.mp (ho.mpr u)
      rw [ex] at hT
      exact hX ⟨T,cT,hT⟩

end Idempotent_Ultrafilters.Higher.Internal.Truth
