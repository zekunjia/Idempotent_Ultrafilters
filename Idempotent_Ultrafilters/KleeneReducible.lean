module

public import Idempotent_Ultrafilters.AnalyticLimit
public import Idempotent_Ultrafilters.PrimarySelective
public import Mathlib.Tactic.DeriveCountable

/-!
# Ultrafilters that are Kleene reducible to a selective ultrafilter

An ultrafilter computed from a P-point admits an analytic description.
For a fixed input, one member of the P-point controls the countably many
queries. A locally consistent table need not certify convergence, but it
must agree with every convergent computation. For a selective oracle,
`Selective.analytic_limit` then gives generation by limits and excludes
free idempotents.

This gives the forward implication of the closure assertion in A. Blass,
*Kleene degrees of ultrafilters* (1985), for the computation rules below.
The decoder for universal application is fixed throughout each reduction.
The theorem is uniform in that decoder; it does not identify the rules
with a particular external numbering of Kleene's schemes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Kleene

open Filter Set Selective
open scoped Classical

/-- Indices for Kleene's schemes over one object of type 2. In `comp g f` the value of `f`
becomes the first argument of `g`. Numerical arguments can be selected by `proj`. -/
inductive Code
  | succ                      -- S1
  | const (q : ℕ)             -- S2
  | proj (i : ℕ)              -- S3, S6
  | comp (g f : Code)         -- S4
  | prec (f g : Code)         -- S5
  | oracle (i : ℕ)            -- S7
  | query (c : Code)          -- S8
  | univ                      -- S9
  deriving Countable

/-- The type-2 characteristic functional, with zero indicating membership. -/
noncomputable def obj (u : Ultrafilter ℕ) (s : ℕ → ℕ) : ℕ :=
  if {n | s n = 0} ∈ u then 0 else 1

/-- `Eval D F α c v r`: the computation with index `c`, number arguments `v` and
function arguments `α 0, α 1, …` relative to the type 2 object `F` has the value `r`. -/
inductive Eval (D : ℕ → Code) (F : (ℕ → ℕ) → ℕ) (α : ℕ → ℕ → ℕ) :
    Code → List ℕ → ℕ → Prop
  | succ (a : ℕ) (v : List ℕ) : Eval D F α .succ (a :: v) (a + 1)
  | const (q : ℕ) (v : List ℕ) : Eval D F α (.const q) v q
  | proj (i : ℕ) (v : List ℕ) (r : ℕ) (h : v[i]? = some r) : Eval D F α (.proj i) v r
  | comp (g f : Code) (v : List ℕ) (b r : ℕ) (hf : Eval D F α f v b)
      (hg : Eval D F α g (b :: v) r) : Eval D F α (.comp g f) v r
  | zero (f g : Code) (v : List ℕ) (r : ℕ) (h : Eval D F α f v r) :
      Eval D F α (.prec f g) (0 :: v) r
  | step (f g : Code) (v : List ℕ) (n m r : ℕ) (h : Eval D F α (.prec f g) (n :: v) m)
      (k : Eval D F α g (m :: n :: v) r) : Eval D F α (.prec f g) ((n + 1) :: v) r
  | oracle (i a : ℕ) (v : List ℕ) : Eval D F α (.oracle i) (a :: v) (α i a)
  | query (c : Code) (v : List ℕ) (s : ℕ → ℕ) (h : ∀ n, Eval D F α c (n :: v) (s n)) :
      Eval D F α (.query c) v (F s)
  | univ (e : ℕ) (v : List ℕ) (r : ℕ) (h : Eval D F α (D e) v r) :
      Eval D F α .univ (e :: v) r

/-- The two function arguments: the input `a` and a fixed real `x`. -/
def args (a x : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := if i = 0 then a else x

/-- One program and one real parameter work for every input, with the
same type-2 oracle and index decoder throughout. -/
def Reducible (D : ℕ → Code) (v u : Ultrafilter ℕ) : Prop :=
  ∃ (c : Code) (x : ℕ → ℕ), ∀ a, Eval D (obj u) (args a x) c [] (obj v a)

variable {D : ℕ → Code} {F : (ℕ → ℕ) → ℕ} {α : ℕ → ℕ → ℕ} {u v : Ultrafilter ℕ}

/-! ## Images and nested queries -/

/-- Rudin–Keisler images are Kleene reducible. -/
theorem reducible_map (u : Ultrafilter ℕ) (f : ℕ → ℕ) : Reducible D (u.map f) u := by
  refine ⟨.query (.comp (.oracle 0) (.oracle 1)), f, fun a => ?_⟩
  have h : obj (u.map f) a = obj u (fun n => a (f n)) := rfl
  rw [h]
  refine Eval.query _ _ _ fun n => ?_
  exact Eval.comp _ _ _ (f n) _ (Eval.oracle 1 n []) (Eval.oracle 0 (f n) [n])

/-- Coding pairs by the positive integers `2^i (2j+1)`. -/
def productPair (i j : ℕ) : ℕ := 2 ^ i * (2 * j + 1)

/-- The coded product of `u` with itself is Kleene reducible
to `u`. So Kleene reducibility, unlike arithmetic reducibility, allows nested queries. -/
theorem reducible_product (u w : Ultrafilter ℕ)
    (hw : ∀ A : Set ℕ, A ∈ w ↔ {i | {j | productPair i j ∈ A} ∈ u} ∈ u) : Reducible D w u := by
  let P : Code := .prec (.comp .succ (.oracle 1)) (.oracle 1)
  refine ⟨.query (.query (.comp (.oracle 0) (.comp P (.proj 1)))), fun m => 2 * m,
    fun a => ?_⟩
  have hP (i j : ℕ) (t : List ℕ) :
      Eval D (obj u) (args a fun m => 2 * m) P (i :: j :: t) (productPair i j) := by
    induction i with
    | zero =>
      have h := Eval.zero (D := D) (F := obj u) (α := args a fun m => 2 * m)
        (.comp .succ (.oracle 1)) (.oracle 1) (j :: t) (2 * j + 1)
        (Eval.comp _ _ _ (2 * j) _ (Eval.oracle 1 j t) (Eval.succ _ _))
      simpa [productPair] using h
    | succ i ih =>
      have h := Eval.step _ _ _ _ _ _ ih (Eval.oracle 1 (productPair i j) (i :: j :: t))
      have e : args a (fun m => 2 * m) 1 (productPair i j) = productPair (i + 1) j := by
        simp only [args, productPair]
        rw [ite_eq_right one_ne_zero, pow_succ', mul_assoc]
      rwa [e] at h
  have h : obj w a = obj u (fun i => obj u fun j => a (productPair i j)) := by
    have hs : {i | obj u (fun j => a (productPair i j)) = 0} =
        {i | {j | productPair i j ∈ {n | a n = 0}} ∈ u} := by
      ext i
      simp [obj]
    unfold obj
    rw [show {n | a n = 0} ∈ w ↔ _ from hw _, ← hs]
    rfl
  rw [h]
  refine Eval.query _ _ _ fun i => Eval.query _ _ _ fun j => ?_
  refine Eval.comp _ _ _ (productPair i j) _ ?_ (Eval.oracle 0 _ _)
  exact Eval.comp _ _ _ i _ (Eval.proj 1 [j, i] i rfl) (hP i j [i])

/-! ## Determinacy of evaluation -/

theorem Eval.unique {c : Code} {l : List ℕ} {r r' : ℕ} (h : Eval D F α c l r)
    (h' : Eval D F α c l r') : r = r' := by
  induction h generalizing r' with
  | succ a l => cases h'; rfl
  | const q l => cases h'; rfl
  | proj i l r h => cases h' with | proj _ _ _ k => exact Option.some.inj (h.symm.trans k)
  | comp g f l b r _ _ ihf ihg =>
    cases h' with | comp _ _ _ b' _ hf hg => obtain rfl := ihf hf; exact ihg hg
  | zero f g l r _ ih => cases h' with | zero _ _ _ _ k => exact ih k
  | step f g l n m r _ _ ih ik =>
    cases h' with | step _ _ _ _ m' _ h k => obtain rfl := ih h; exact ik k
  | oracle i a l => cases h'; rfl
  | query c l s _ ih =>
    cases h' with | query _ _ s' h => rw [show s = s' from funext fun n => ih n (h n)]
  | univ e l r _ ih => cases h' with | univ _ _ _ k => exact ih k

/-! ## Computations in which a set `B` replaces the ultrafilter

`g` lists claimed values, increased by one; the value `0` means that nothing is claimed.
`w` bounds the exceptions at the queries. `Ok` checks local consistency,
not well-foundedness. Soundness is only needed at nodes where the actual
computation converges, and is proved by induction on its evaluation. -/

abbrev Node := Code × List ℕ

def Ok (D : ℕ → Code) (α : ℕ → ℕ → ℕ) (B : Set ℕ) (g w : Node → ℕ) :
    Code → List ℕ → Prop
  | .succ, a :: l => g (.succ, a :: l) = a + 2
  | .succ, [] => False
  | .const q, l => g (.const q, l) = q + 1
  | .proj i, l => some (g (.proj i, l)) = l[i]?.map (· + 1)
  | .comp k f, l => g (f, l) ≠ 0 ∧ g (.comp k f, l) = g (k, (g (f, l) - 1) :: l)
  | .prec _ _, [] => False
  | .prec f k, 0 :: l => g (.prec f k, 0 :: l) = g (f, l)
  | .prec f k, (n + 1) :: l => g (.prec f k, n :: l) ≠ 0 ∧
      g (.prec f k, (n + 1) :: l) = g (k, (g (.prec f k, n :: l) - 1) :: n :: l)
  | .oracle i, a :: l => g (.oracle i, a :: l) = α i a + 1
  | .oracle _, [] => False
  | .query c, l => (∀ n, g (c, n :: l) ≠ 0) ∧
      ((g (.query c, l) = 1 ∧ ∀ n, w (.query c, l) ≤ n → n ∈ B → g (c, n :: l) = 1) ∨
       (g (.query c, l) = 2 ∧ ∀ n, w (.query c, l) ≤ n → n ∈ B → g (c, n :: l) ≠ 1))
  | .univ, e :: l => g (.univ, e :: l) = g (D e, l)
  | .univ, [] => False

/-- All nonzero entries meet the local constraints. -/
def Valid (D : ℕ → Code) (α : ℕ → ℕ → ℕ) (B : Set ℕ) (g w : Node → ℕ) : Prop :=
  ∀ c l, g (c, l) = 0 ∨ Ok D α B g w c l

/-- If `B ∈ u`, a claimed value agrees with any actual evaluation relative to `u`. -/
theorem Valid.sound {B : Set ℕ} {g w : Node → ℕ} (hg : Valid D α B g w) (hu : Free u)
    (hB : B ∈ u) {c : Code} {l : List ℕ} {r : ℕ} (h : Eval D (obj u) α c l r)
    (h0 : g (c, l) ≠ 0) : g (c, l) = r + 1 := by
  induction h with
  | succ a l => exact (hg _ _).resolve_left h0
  | const q l => exact (hg _ _).resolve_left h0
  | proj i l r h =>
    have k : some (g (.proj i, l)) = l[i]?.map (· + 1) := (hg _ _).resolve_left h0
    rw [h] at k
    exact Option.some.inj k
  | comp k f l b r _ _ ihf ihg =>
    obtain ⟨h1, h2⟩ := (hg (.comp k f) l).resolve_left h0
    rw [ihf h1, Nat.add_sub_cancel] at h2
    rw [h2] at h0 ⊢
    exact ihg h0
  | zero f k l r _ ih =>
    have h2 : g (.prec f k, 0 :: l) = g (f, l) := (hg (.prec f k) (0 :: l)).resolve_left h0
    rw [h2] at h0 ⊢
    exact ih h0
  | step f k l n m r _ _ ih ik =>
    obtain ⟨h1, h2⟩ := (hg (.prec f k) ((n + 1) :: l)).resolve_left h0
    rw [ih h1, Nat.add_sub_cancel] at h2
    rw [h2] at h0 ⊢
    exact ik h0
  | oracle i a l => exact (hg _ _).resolve_left h0
  | query c l s _ ih =>
    obtain ⟨h1, h2⟩ := (hg (.query c) l).resolve_left h0
    have hs (n : ℕ) : g (c, n :: l) = s n + 1 := ih n (h1 n)
    have ht := inter_mem hB (hu.tail (w (.query c, l)))
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have hz : {n | s n = 0} ∈ u := by
        refine mem_of_superset ht fun n hn => ?_
        have := h3 n hn.2 hn.1
        rw [hs n] at this
        exact Nat.succ.inj this
      rw [h2, obj, ite_eq_left hz]
    · have hz : {n | s n = 0} ∉ u := by
        intro hz
        obtain ⟨n, hn, hn0⟩ := Ultrafilter.nonempty_of_mem (inter_mem ht hz)
        have := h3 n hn.2 hn.1
        rw [hs n, show s n = 0 from hn0] at this
        exact this rfl
      rw [h2, obj, ite_eq_right hz]
  | univ e l r _ ih =>
    have h2 : g (.univ, e :: l) = g (D e, l) := (hg .univ (e :: l)).resolve_left h0
    rw [h2] at h0 ⊢
    exact ih h0

/-- For a P-point `u` one set in `u` justifies the values of all computations. -/
theorem exists_valid (hu : PPoint u) (α : ℕ → ℕ → ℕ) :
    ∃ B ∈ u, ∃ g w, Valid D α B g w ∧
      ∀ c l r, Eval D (obj u) α c l r → g (c, l) = r + 1 := by
  let E := Eval D (obj u) α
  let g : Node → ℕ := fun q => if h : ∃ r, E q.1 q.2 r then h.choose + 1 else 0
  have hg {c l r} (h : E c l r) : g (c, l) = r + 1 := by
    have hr : ∃ r, E c l r := ⟨r, h⟩
    simp only [g, dite_eq_left hr]
    exact congrArg (· + 1) (hr.choose_spec.unique h)
  -- Decide the zero set of each query before taking one pseudointersection.
  let Z : Node → Set ℕ := fun q =>
    if {n | g (q.1, n :: q.2) = 1} ∈ u then {n | g (q.1, n :: q.2) = 1}
    else {n | g (q.1, n :: q.2) = 1}ᶜ
  have hZ (q : Node) : Z q ∈ u := by
    by_cases h : {n | g (q.1, n :: q.2) = 1} ∈ u
    · simp only [Z, ite_eq_left h]; exact h
    · simp only [Z, ite_eq_right h]; exact Ultrafilter.compl_mem_iff_notMem.2 h
  have : Nonempty Node := ⟨.succ, []⟩
  obtain ⟨enum, onto⟩ := exists_surjective_nat Node
  obtain ⟨B, hB, hb⟩ := hu.2 (Z ∘ enum) (fun i => hZ (enum i))
  have bounds (q : Node) : ∃ k, ∀ n, k ≤ n → n ∈ B → n ∈ Z q := by
    obtain ⟨i, rfl⟩ := onto q
    exact hb i
  choose W hW using bounds
  let w : Node → ℕ := fun q => match q.1 with | .query c => W (c, q.2) | _ => 0
  refine ⟨B, hB, g, w, ?_, fun c l r h => hg h⟩
  intro c l
  by_cases hr : ∃ r, E c l r
  swap
  · exact Or.inl (by simp only [g, dite_eq_right hr])
  right
  obtain ⟨r, h⟩ := hr
  have h' := h
  cases h with
  | succ a l => exact hg h'
  | const q l => exact hg h'
  | proj i l r k => change some _ = _; rw [hg h', k]; rfl
  | comp k f l b r hf hk =>
    refine ⟨by rw [hg hf]; exact Nat.succ_ne_zero _, ?_⟩
    rw [hg h', hg hf, Nat.add_sub_cancel, hg hk]
  | zero f k l r hf => change g _ = g _; rw [hg h', hg hf]
  | step f k l n m r hn hk =>
    refine ⟨by rw [hg hn]; exact Nat.succ_ne_zero _, ?_⟩
    rw [hg h', hg hn, Nat.add_sub_cancel, hg hk]
  | oracle i a l => exact hg h'
  | query c l s hs =>
    have h1 (n : ℕ) : g (c, n :: l) = s n + 1 := hg (hs n)
    have h2 : {n | g (c, n :: l) = 1} = {n | s n = 0} := by
      ext n; simp [h1 n]
    refine ⟨fun n => by rw [h1 n]; exact Nat.succ_ne_zero _, ?_⟩
    have hw : w (.query c, l) = W (c, l) := rfl
    by_cases hz : {n | s n = 0} ∈ u
    · left
      refine ⟨by rw [hg h', obj, ite_eq_left hz], fun n hn hnB => ?_⟩
      have := hW (c, l) n (hw ▸ hn) hnB
      simp only [Z, h2, ite_eq_left hz] at this
      rw [h1 n, show s n = 0 from this]
    · right
      refine ⟨by rw [hg h', obj, ite_eq_right hz], fun n hn hnB => ?_⟩
      have := hW (c, l) n (hw ▸ hn) hnB
      simp only [Z, h2, ite_eq_right hz] at this
      rw [h1 n]
      exact fun hs0 => this (Nat.succ.inj hs0)
  | univ e l r hr => change g _ = g _; rw [hg h', hg hr]

/-! ## The relation is analytic -/

/-- The function with zeros exactly on the set coded by `a`. -/
private def fn (a : Bits) (n : ℕ) : ℕ := if a n = true then 0 else 1

-- A single Baire-space witness codes both the values and the exception bounds.
private noncomputable def slot : Bool × Node → ℕ :=
  (Countable.exists_injective_nat (Bool × Node)).choose

private noncomputable def left (z : Witness) (q : Node) : ℕ := z (slot (false, q))
private noncomputable def right (z : Witness) (q : Node) : ℕ := z (slot (true, q))

private theorem exists_code (g w : Node → ℕ) : ∃ z : Witness, left z = g ∧ right z = w := by
  have inj : Function.Injective slot := (Countable.exists_injective_nat (Bool × Node)).choose_spec
  let data : Bool × Node → ℕ := fun (b, q) => if b then w q else g q
  refine ⟨Function.extend slot data (fun _ => 0), ?_, ?_⟩
  · funext q
    exact inj.extend_apply data _ (false, q)
  · funext q
    exact inj.extend_apply data _ (true, q)

/-- `Γ D c x a y`: a locally consistent table, with the set coded by `y` in place of
the ultrafilter, says that `c` has the value `0` at the input coded by `a`. -/
private def Γ (D : ℕ → Code) (c : Code) (x : ℕ → ℕ) (a y : Bits) : Prop :=
  ∃ z : Witness, Valid D (args (fn a) x) (supp y) (left z) (right z) ∧ left z (c, []) = 1

section Closed

private abbrev Pt := Bits × Bits × Witness

private theorem cont_left (q : Node) : Continuous fun t : Pt => left t.2.2 q :=
  (continuous_apply _).comp (continuous_snd.comp continuous_snd)

private theorem cont_right (q : Node) : Continuous fun t : Pt => right t.2.2 q :=
  (continuous_apply _).comp (continuous_snd.comp continuous_snd)

private theorem cont_bit (n : ℕ) : Continuous fun t : Pt => t.2.1 n :=
  (continuous_apply _).comp (continuous_fst.comp continuous_snd)

private theorem cont_args (x : ℕ → ℕ) (i n : ℕ) :
    Continuous fun t : Pt => args (fn t.1) x i n := by
  by_cases hi : i = 0
  · subst hi
    have : Continuous fun b : Bool => if b = true then 0 else 1 :=
      continuous_of_discreteTopology
    exact this.comp ((continuous_apply n).comp continuous_fst)
  · simp only [args, ite_eq_right hi]
    exact continuous_const

/-- Reading a value at a node that itself depends continuously on the point. -/
private theorem cont_at {h : Pt → ℕ} (hh : Continuous h) (k : ℕ → Node) :
    Continuous fun t : Pt => left t.2.2 (k (h t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have he : ∀ᶠ s in nhds t, h s = h t :=
    hh.continuousAt.eventually (IsOpen.mem_nhds (isOpen_discrete {h t}) rfl)
  exact (cont_left (k (h t))).continuousAt.congr (he.mono fun s hs => by
    change left s.2.2 (k (h t)) = left s.2.2 (k (h s)); rw [hs])

private theorem closed_of {T : Type} [TopologicalSpace T] [DiscreteTopology T] {f : Pt → T}
    (hf : Continuous f) (P : T → Prop) : IsClosed {t | P (f t)} :=
  (isClosed_discrete {s | P s}).preimage hf

private theorem closed_ok (x : ℕ → ℕ) (c : Code) (l : List ℕ) :
    IsClosed {t : Pt | Ok D (args (fn t.1) x) (supp t.2.1) (left t.2.2) (right t.2.2) c l} := by
  cases c with
  | succ =>
    cases l with
    | nil => exact isClosed_empty
    | cons a l => exact closed_of (cont_left _) (fun m => m = a + 2)
  | const q => exact closed_of (cont_left _) (fun m => m = q + 1)
  | proj i => exact closed_of (cont_left _) (fun m => some m = l[i]?.map (· + 1))
  | comp k f =>
    have h := (cont_left (f, l)).prodMk ((cont_left (.comp k f, l)).prodMk
      (cont_at (cont_left (f, l)) fun m => (k, (m - 1) :: l)))
    exact closed_of h (fun m => m.1 ≠ 0 ∧ m.2.1 = m.2.2)
  | prec f k =>
    cases l with
    | nil => exact isClosed_empty
    | cons n l =>
      cases n with
      | zero =>
        exact closed_of ((cont_left (.prec f k, 0 :: l)).prodMk (cont_left (f, l)))
          (fun m => m.1 = m.2)
      | succ n =>
        have h := (cont_left (.prec f k, n :: l)).prodMk
          ((cont_left (.prec f k, (n + 1) :: l)).prodMk
            (cont_at (cont_left (.prec f k, n :: l)) fun m => (k, (m - 1) :: n :: l)))
        exact closed_of h (fun m => m.1 ≠ 0 ∧ m.2.1 = m.2.2)
  | oracle i =>
    cases l with
    | nil => exact isClosed_empty
    | cons a l =>
      exact closed_of ((cont_left (.oracle i, a :: l)).prodMk (cont_args x i a))
        (fun m => m.1 = m.2 + 1)
  | query c =>
    have h1 : IsClosed {t : Pt | ∀ n, left t.2.2 (c, n :: l) ≠ 0} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun n => closed_of (cont_left _) (fun m => m ≠ 0)
    have h2 (P : ℕ → Prop) : IsClosed {t : Pt | ∀ n, right t.2.2 (.query c, l) ≤ n →
        n ∈ supp t.2.1 → P (left t.2.2 (c, n :: l))} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun n => closed_of ((cont_right (.query c, l)).prodMk
        ((cont_bit n).prodMk (cont_left (c, n :: l))))
        (fun m => m.1 ≤ n → m.2.1 = true → P m.2.2)
    have h3 (j : ℕ) : IsClosed {t : Pt | left t.2.2 (.query c, l) = j} :=
      closed_of (cont_left _) (fun m => m = j)
    exact h1.inter (((h3 1).inter (h2 fun m => m = 1)).union
      ((h3 2).inter (h2 fun m => m ≠ 1)))
  | univ =>
    cases l with
    | nil => exact isClosed_empty
    | cons e l =>
      exact closed_of ((cont_left (.univ, e :: l)).prodMk (cont_left (D e, l)))
        (fun m => m.1 = m.2)

private theorem analytic (c : Code) (x : ℕ → ℕ) : Analytic (Γ D c x) := by
  refine ⟨{t | Valid D (args (fn t.1) x) (supp t.2.1) (left t.2.2) (right t.2.2) ∧
    left t.2.2 (c, []) = 1}, ?_, fun a y => Iff.rfl⟩
  have h : IsClosed {t : Pt | ∀ c l, left t.2.2 (c, l) = 0 ∨
      Ok D (args (fn t.1) x) (supp t.2.1) (left t.2.2) (right t.2.2) c l} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun c => ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun l =>
      (closed_of (cont_left _) (fun m => m = 0)).union (closed_ok x c l)
  exact h.inter (closed_of (cont_left _) (fun m => m = 1))

end Closed

/-! ## Closure under free images and sums -/

/-- The sum of the `w n` along `r`, with pairs coded by `Nat.pair`. -/
def sum (r : UF) (w : ℕ → UF) : UF := r.bind fun n => (w n).map (Nat.pair n)

theorem mem_sum {r : UF} {w : ℕ → UF} (A : Set ℕ) :
    A ∈ sum r w ↔ {n | {m | Nat.pair n m ∈ A} ∈ w n} ∈ r := Iff.rfl

/-- For free `u`, the least family containing `u` and closed under
free Rudin–Keisler images and ultrafilter sums. -/
inductive Closure (u : UF) : UF → Prop
  | self : Closure u u
  | image (r : UF) (f : ℕ → ℕ) (h : Closure u r) (hf : Free (r.map f)) :
      Closure u (r.map f)
  | sum (r : UF) (w : ℕ → UF) (h : Closure u r) (hw : ∀ n, Closure u (w n)) :
      Closure u (sum r w)

theorem Closure.free (h : Closure u v) (hu : Free u) : Free v := by
  induction h with
  | self => exact hu
  | image r f _ hf => exact hf
  | sum r w _ _ ih _ =>
    intro k hk
    obtain ⟨n, hn, hn'⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem ((mem_sum _).1 hk) (ih.tail (k + 1)))
    obtain ⟨m, hm⟩ := Ultrafilter.nonempty_of_mem hn
    have h1 : Nat.pair n m = k := hm
    have h2 : k + 1 ≤ n := hn'
    have h3 := Nat.left_le_pair n m
    omega

private theorem generated_sum {r : UF} (h : Generated u r) {w : ℕ → UF}
    (hw : ∀ n, Generated u (w n)) : Generated u (sum r w) := by
  induction h with
  | point n => exact (hw n).image (Nat.pair n)
  | @limit r f e _ ih =>
    exact .limit (f := fun i => Kleene.sum (f i) w)
      (fun A => e {n | {m | Nat.pair n m ∈ A} ∈ w n}) ih

/-- The members of the closure of `u` are the free ultrafilters that are generated from
the principal ones by limits along `u`. -/
theorem closure_iff (hu : Free u) : Closure u v ↔ Generated u v ∧ Free v := by
  constructor
  · intro h
    refine ⟨?_, h.free hu⟩
    induction h with
    | self => exact .limit (f := fun n => pure n) (fun A => Iff.rfl) fun n => .point n
    | image r f _ _ ih => exact ih.image f
    | sum r w _ _ ih iw => exact generated_sum ih iw
  · rintro ⟨h, hv⟩
    induction h with
    | point n => exact absurd (show {n} ∈ (pure n : UF) from rfl) (hv n)
    | @limit r f e _ ih =>
      -- On a large set the terms are either all free or all principal.
      by_cases hF : {i | Free (f i)} ∈ u
      · let w : ℕ → UF := fun i => if Free (f i) then f i else u
        have hw (i : ℕ) : Closure u (w i) := by
          by_cases h : Free (f i)
          · rw [show w i = f i from ite_eq_left h]; exact ih i h
          · rw [show w i = u from ite_eq_right h]; exact .self
        have hr : r = (Kleene.sum u w).map fun k => (Nat.unpair k).2 := by
          apply Ultrafilter.ext
          intro A
          have h1 : A ∈ (Kleene.sum u w).map (fun k => (Nat.unpair k).2) ↔
              {i | A ∈ w i} ∈ u := by
            rw [Ultrafilter.mem_map, mem_sum]
            simp only [mem_preimage, Nat.unpair_pair]
            exact Iff.rfl
          rw [h1, e]
          change (∀ᶠ i in u, A ∈ f i) ↔ ∀ᶠ i in u, A ∈ w i
          apply eventually_congr
          filter_upwards [hF] with i hi
          rw [show w i = f i from ite_eq_left hi]
        rw [hr] at hv ⊢
        exact .image _ _ (.sum u w .self hw) hv
      · have hF' := Ultrafilter.compl_mem_iff_notMem.2 hF
        choose! k hk using fun i (h : ¬ Free (f i)) => point_of_not_free h
        have hr : r = u.map k := by
          apply Ultrafilter.ext
          intro A
          rw [e, Ultrafilter.mem_map]
          change (∀ᶠ i in u, A ∈ f i) ↔ ∀ᶠ i in u, k i ∈ A
          apply eventually_congr
          filter_upwards [hF'] with i hi
          rw [hk i hi, Ultrafilter.mem_pure]
        rw [hr] at hv ⊢
        exact .image _ _ .self hv

/-! ## From computations to analytic witnesses and limits -/

private theorem zeros_fn (a : Bits) : {n | fn a n = 0} = supp a := by
  ext n
  by_cases h : a n = true <;> simp [fn, supp, h]

/-- An ultrafilter that is Kleene reducible to a P-point `u` is defined along `u` by an
analytic relation. -/
theorem Reducible.analytic_definition (hu : PPoint u) (h : Reducible D v u) :
    ∃ Γ : Bits → Bits → Prop, Analytic Γ ∧
      ∀ a, supp a ∈ v ↔ ∃ y, supp y ∈ u ∧ Γ a y := by
  obtain ⟨c, x, hc⟩ := h
  refine ⟨Γ D c x, analytic c x, fun a => ?_⟩
  have hz : obj v (fn a) = 0 ↔ supp a ∈ v := by
    rw [← zeros_fn a]
    by_cases k : {n | fn a n = 0} ∈ v <;> simp [obj, k]
  constructor
  · intro ha
    obtain ⟨B, hB, g, w, hg, he⟩ := exists_valid (D := D) hu (args (fn a) x)
    obtain ⟨z, rfl, rfl⟩ := exists_code g w
    refine ⟨fun n => decide (n ∈ B), ?_, z, ?_, ?_⟩
    · simpa [supp] using hB
    · simpa [supp] using hg
    · rw [he _ _ _ (hc (fn a)), hz.2 ha]
  · rintro ⟨y, hy, z, hg, h1⟩
    have := hg.sound hu.1 hy (hc (fn a)) (by rw [h1]; exact one_ne_zero)
    rw [h1] at this
    exact hz.1 (Nat.succ.inj this).symm

/-- A free ultrafilter that is Kleene reducible to a selective ultrafilter `u` is generated
from the principal ultrafilters by limits along `u`. In particular it is not idempotent. -/
theorem generated (hu : IsSelective u) (hv : Free v) (h : Reducible D v u) :
    Generated u v ∧ ¬ Idempotent v := by
  obtain ⟨Γ, ha, he⟩ := h.analytic_definition hu.selects.pPoint
  exact analytic_limit hu ha he hv

/-- The forward inclusion in the closure characterization, for every choice
of decoder in the evaluation rules above. -/
theorem reasonable_conjecture (hu : IsSelective u) (hv : Free v) (h : Reducible D v u) :
    Closure u v :=
  (closure_iff hu.1).2 ⟨(generated hu hv h).1, hv⟩

end Idempotent_Ultrafilters.Kleene
