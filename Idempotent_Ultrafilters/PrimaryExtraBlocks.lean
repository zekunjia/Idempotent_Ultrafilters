module

public import Idempotent_Ultrafilters.PrimaryExtraPair
public import Mathlib.Data.List.Destutter

/-!
# Counting quantifier blocks

Pack adjacent quantifiers of the same kind by replacing their two variables
by the projections of a single variable. The two projections are numerical
terms. Neither the real parameter nor the assignment is changed.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary

/-- Collapse each nonempty run to a single quantifier. -/
def blocks (qs : List Bool) : List Bool := qs.destutter (· ≠ ·)

/-- Start existentially and alternate, including a single dummy existential
when the input prefix is empty. -/
def sigmaPrefix (qs : List Bool) : List Bool := blocks (false :: qs)

theorem blocks_cons (b a : Bool) (qs : List Bool) :
    blocks (b :: a :: qs) =
      if b ≠ a then b :: blocks (a :: qs) else blocks (b :: qs) := rfl

theorem blocks_head (b : Bool) (qs : List Bool) : ∃ rs, blocks (b :: qs) = b :: rs := by
  induction qs with
  | nil => exact ⟨[],rfl⟩
  | cons a qs ih =>
    rw [blocks_cons]
    split
    · exact ⟨_,rfl⟩
    · exact ih

theorem sigmaPrefix_spec (qs : List Bool) :
    (sigmaPrefix qs).head? = some false ∧
    (sigmaPrefix qs).IsChain (· ≠ ·) ∧
    (sigmaPrefix qs).length ≤ (blocks qs).length + 1 := by
  unfold sigmaPrefix
  refine ⟨?_,List.isChain_destutter ..,?_⟩
  · obtain ⟨_,eq⟩ := blocks_head false qs
    rw [eq]; rfl
  cases qs with
  | nil => exact le_rfl
  | cons b qs =>
    rw [blocks_cons]
    cases b
    · exact Nat.le_succ _
    · exact le_rfl

namespace Term

def liftUnder (σ : ℕ → Term) : ℕ → ℕ → Term
  | 0 => σ
  | n+1 => under (liftUnder σ n)

theorem Supplies.prepend {x : ℕ → Bool} {B : ℕ → ℕ} {σ : ℕ → Term}
    {v w : List ℕ} (h : Supplies x B σ v w) (a : List ℕ) :
    Supplies x B (liftUnder σ a.length) (a ++ v) (a ++ w) := by
  induction a with
  | nil => exact h
  | cons i a ih => exact ih.under_var i

def unpack : ℕ → Term
  | 0 => (arg 0).project true
  | 1 => (arg 0).project false
  | n+2 => arg (n+1)

theorem supplies_pair (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) (i j : ℕ) :
    Supplies x B unpack (j :: i :: v) (Nat.pair i j :: v) := by
  rintro (_|_|n)
  · rw [unpack,eval_project]
    change (Nat.pair i j).unpair.2 = j
    rw [Nat.unpair_pair]
  · rw [unpack,eval_project]
    change (Nat.pair i j).unpair.1 = i
    rw [Nat.unpair_pair]
  · rfl

end Term

private def pref (qs : List Bool) (t : Term) (U : Ultrafilter ℕ)
    (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :=
  QEval qs (fun a => support (t.query x B (a.reverse ++ v)) ∈ U)

private theorem pref_exists (qs : List Bool) (t : Term) (U : Ultrafilter ℕ)
    (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    pref (false :: qs) t U x B v ↔ ∃ i, pref qs t U x B (i :: v) := by
  simp only [pref,QEval,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem pref_forall (qs : List Bool) (t : Term) (U : Ultrafilter ℕ)
    (x : ℕ → Bool) (B : ℕ → ℕ) (v : List ℕ) :
    pref (true :: qs) t U x B v ↔ ∀ i, pref qs t U x B (i :: v) := by
  simp only [pref,QEval,List.reverse_cons,List.append_assoc,List.singleton_append]

private def move (qs : List Bool) (t : Term) (σ : ℕ → Term) :=
  t.substitute .param (Term.under (Term.liftUnder σ qs.length))

private theorem pref_move (qs : List Bool) (t : Term) (U : Ultrafilter ℕ)
    {x : ℕ → Bool} {B : ℕ → ℕ} {σ : ℕ → Term} {v w : List ℕ}
    (h : Term.Supplies x B σ v w) :
    pref qs t U x B v ↔ pref qs (move qs t σ) U x B w := by
  apply QEval.congr_len
  intro a ha
  have d := h.prepend a.reverse
  rw [List.length_reverse,ha] at d
  rw [move,Term.query_substitute t d]

private theorem merge (b : Bool) (qs : List Bool) (t : Term) :
    ∃ s : Term, ∀ U x B v, pref (b :: b :: qs) t U x B v ↔ pref (b :: qs) s U x B v := by
  let s := move qs t Term.unpack
  refine ⟨s, ?_⟩
  intro U x B v
  have eq (i j : ℕ) :
      pref qs t U x B (j :: i :: v) ↔ pref qs s U x B (Nat.pair i j :: v) :=
    pref_move qs t U (Term.supplies_pair x B v i j)
  cases b
  · simp only [pref_exists]
    constructor
    · rintro ⟨i,j,e⟩
      exact ⟨_,(eq i j).mp e⟩
    · rintro ⟨n,e⟩
      refine ⟨n.unpair.1,n.unpair.2,(eq _ _).mpr ?_⟩
      rwa [Nat.pair_unpair]
  · simp only [pref_forall]
    constructor
    · intro h n
      have e := (eq _ _).mp (h n.unpair.1 n.unpair.2)
      rwa [Nat.pair_unpair] at e
    · exact fun h i j => (eq i j).mpr (h _)

private theorem compress (qs : List Bool) (t : Term) :
    ∃ s : Term, ∀ U x B v, pref qs t U x B v ↔ pref (blocks qs) s U x B v := by
  induction qs with
  | nil => exact ⟨t,fun _ _ _ _ => Iff.rfl⟩
  | cons b qs ih =>
    obtain ⟨s,hs⟩ := ih
    have e (U x B v) : pref (b :: qs) t U x B v ↔ pref (b :: blocks qs) s U x B v := by
      cases b
      · rw [pref_exists,pref_exists]
        exact exists_congr fun _ => hs _ _ _ _
      · rw [pref_forall,pref_forall]
        exact forall_congr' fun _ => hs _ _ _ _
    cases qs with
    | nil => exact ⟨s,e⟩
    | cons a qs =>
      rw [blocks_cons]
      split
      · exact ⟨s,e⟩
      next h =>
        obtain rfl := not_ne_iff.mp h
        obtain ⟨rs,hrs⟩ := blocks_head b qs
        rw [hrs] at e ⊢
        obtain ⟨u,hu⟩ := merge b rs s
        exact ⟨u,fun U x B v => (e U x B v).trans (hu U x B v)⟩

/-- The normalized prefix has one numerical quantifier per block, with at
most one extra initial existential. All term transformations are uniform in
the oracle, both streams, and the original free variables. -/
theorem Formula.sigma_blocks (f : Formula) :
    ∃ s : Term, ∀ U x B v, f.eval U x B v ↔
      (quantify (sigmaPrefix f.quantifiers) (.ask s)).eval U x B v := by
  let σ := fun i => Term.arg (i+1)
  let t := move f.quantifiers f.matrix σ
  obtain ⟨s,hs⟩ := compress (false :: f.quantifiers) t
  refine ⟨s,?_⟩
  intro U x B v
  rw [f.prenex,eval_quantify]
  refine Iff.trans ?_ (hs U x B v)
  rw [pref_exists]
  have e (i : ℕ) := pref_move f.quantifiers f.matrix U
    (show Term.Supplies x B σ v (i :: v) from fun _ => rfl)
  exact ⟨fun h => ⟨0,(e 0).mp h⟩,fun ⟨i,h⟩ => (e i).mpr h⟩

/-- No query is necessary in the normalized matrix if the starting
formula is already free of oracle atoms. -/
theorem Formula.NoOracle.sigma_blocks {f : Formula} (h : f.NoOracle) :
    ∃ s : Term, ∀ U x B v, f.eval U x B v ↔
      (quantify (sigmaPrefix f.quantifiers) (.equal s .zero)).eval U x B v := by
  obtain ⟨s,hs⟩ := f.sigma_blocks
  refine ⟨s.atZero,?_⟩
  intro U x B v
  rw [h.change U (pure 0),hs,eval_quantify,eval_quantify]
  apply QEval.congr
  intro a
  rw [eval,eval,Term.eval_atZero,Term.eval]
  exact ⟨fun e => of_decide_eq_true e,fun e => decide_eq_true e⟩

/-- A specified prefix, including a prefix supplied by a continuous
reduction, can be compressed with no initial padding. -/
theorem AtPrefix.blocks {qs : List Bool} {U : Ultrafilter ℕ} {D : Set ℕ → Prop}
    (h : AtPrefix qs U D) : AtPrefix (Primary.blocks qs) U D := by
  obtain ⟨f,B,v,hf,he⟩ := h
  obtain ⟨t,_,ht⟩ := f.one_query hf
  obtain ⟨s,hs⟩ := compress qs t
  refine ⟨.ask s,B,v,rfl,?_⟩
  intro x
  rw [he,Formula.eval_quantify,Formula.eval_quantify]
  exact (QEval.congr qs (fun _ => ht U x B _)).trans (hs U x B v)

end Idempotent_Ultrafilters.Primary
