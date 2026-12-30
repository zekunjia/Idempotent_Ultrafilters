module

public import Idempotent_Ultrafilters.GamifiedKatetov
public import Idempotent_Ultrafilters.KleeneReducible
public import Idempotent_Ultrafilters.PPointReducible

/-!
# Generated ultrafilters are Kleene reducible

If `v` is generated from the principal ultrafilters by limits along `u`, then `v` is Kleene
reducible to `u`. This is the converse of `Kleene.generated`. It holds for every ultrafilter
`u`, and it is due to A. Blass, *Kleene degrees of ultrafilters* (1985), Lemmas 1 and 2. The
decoder for universal application has to list two fixed programs, `leaf` and `node`. A decoder
that lists all programs does. For selective `u` the two directions together are the conjecture
on page 38 there.

A generated ultrafilter is given by a well-founded tree of limits along `u` whose leaves are
labelled with numbers. The real parameter contains the tree and, for each vertex, the index of
the program to be run there.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Kleene

open Filter Set Selective
open scoped Classical

variable {D : ℕ → Code} {F : (ℕ → ℕ) → ℕ} {α : ℕ → ℕ → ℕ} {u v : Ultrafilter ℕ}

/-! ## Trees of limits -/

/-- A vertex `s` is a leaf labelled `m` if `label s = some m`. Otherwise its children
are the vertices `child s n`. -/
structure Table where
  label : ℕ → Option ℕ
  child : ℕ → ℕ → ℕ

/-- The subtree of `T` at the vertex `s` is well-founded and yields the ultrafilter `v`. -/
inductive Table.Yields (T : Table) (u : UF) : ℕ → UF → Prop
  | leaf (s m : ℕ) (h : T.label s = some m) : T.Yields u s (pure m)
  | node (s : ℕ) (r : UF) (f : ℕ → UF) (h : T.label s = none) (e : Limits u r f)
      (k : ∀ n, T.Yields u (T.child s n) (f n)) : T.Yields u s r

/-- Every ultrafilter generated along `u` comes from a tree. -/
theorem exists_table (h : Generated u v) : ∃ (T : Table) (s : ℕ), T.Yields u s v := by
  induction h with
  | point m => exact ⟨⟨fun _ => some m, fun _ _ => 0⟩, 0, .leaf _ _ rfl⟩
  | @limit r f e _ ih =>
    choose T s hT using ih
    -- The root is `0`. The vertex `t` of the `n`th tree becomes `Nat.pair n t + 1`.
    let S : Table :=
      ⟨fun k => if k = 0 then none else (T (k - 1).unpair.1).label (k - 1).unpair.2,
        fun k n => if k = 0 then Nat.pair n (s n) + 1 else
          Nat.pair (k - 1).unpair.1 ((T (k - 1).unpair.1).child (k - 1).unpair.2 n) + 1⟩
    have up (n t : ℕ) (w : UF) (k : (T n).Yields u t w) : S.Yields u (Nat.pair n t + 1) w := by
      induction k with
      | leaf t m k => exact .leaf _ _ (by simpa [S] using k)
      | node t w g k e _ ih =>
        exact .node _ _ g (by simpa [S] using k) e fun i => by simpa [S] using ih i
    exact ⟨S, 0, .node _ _ f (by simp [S]) e fun n => by simpa [S] using up n (s n) _ (hT n)⟩

/-! ## Programs -/

theorem productPair_inj {i j k l : ℕ} (h : productPair i j = productPair k l) :
    i = k ∧ j = l := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => simp only [productPair] at h; omega
    | succ k => simp only [productPair, pow_succ'] at h; rw [mul_assoc] at h; omega
  | succ i ih =>
    cases k with
    | zero => simp only [productPair, pow_succ'] at h; rw [mul_assoc] at h; omega
    | succ k =>
      have h' : productPair i j = productPair k l := by
        simp only [productPair, pow_succ'] at h ⊢
        rw [mul_assoc, mul_assoc] at h
        omega
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

/-- Twice the first argument. -/
def dbl : Code := .comp (.prec (.proj 0) (.comp .succ (.proj 0))) (.proj 0)

theorem eval_dbl (a : ℕ) (l : List ℕ) : Eval D F α dbl (a :: l) (2 * a) := by
  have h (b : ℕ) (k : ℕ) (t : List ℕ) :
      Eval D F α (.prec (.proj 0) (.comp .succ (.proj 0))) (k :: b :: t) (k + b) := by
    induction k with
    | zero => rw [zero_add]; exact .zero _ _ _ _ (.proj 0 _ b rfl)
    | succ k ih =>
      rw [Nat.succ_add]
      exact .step _ _ _ _ _ _ ih (.comp _ _ _ (k + b) _ (.proj 0 _ _ rfl) (.succ _ _))
  rw [two_mul]
  exact .comp _ _ _ a _ (.proj 0 _ a rfl) (h a a l)

/-- The code `productPair i j` of the first argument `i` and the argument `j` at place `k + 1`. -/
def pair (k : ℕ) : Code := .prec (.comp .succ (.comp dbl (.proj k))) dbl

theorem eval_pair {k j : ℕ} {l : List ℕ} (h : l[k]? = some j) (i : ℕ) :
    Eval D F α (pair k) (i :: l) (productPair i j) := by
  induction i with
  | zero =>
    have e : productPair 0 j = 2 * j + 1 := by simp [productPair]
    rw [e]
    exact .zero _ _ _ _ (.comp _ _ _ (2 * j) _
      (.comp _ _ _ j _ (.proj k _ j h) (eval_dbl j l)) (.succ _ _))
  | succ i ih =>
    have e : productPair (i + 1) j = 2 * productPair i j := by
      simp only [productPair, pow_succ']; ring
    rw [e]
    exact .step _ _ _ _ _ _ ih (eval_dbl _ _)

/-- Reads the program index of a vertex in the parameter and runs that program there. -/
def run : Code := .comp .univ (.comp (.oracle 1) (.comp (pair 0) (.const 0)))

/-- The program at a leaf: it tests the input at the label. -/
def leaf : Code :=
  .comp (.prec (.const 0) (.const 1)) (.comp (.oracle 0) (.comp (.oracle 1)
    (.comp (pair 0) (.const 1))))

/-- The program at the other vertices: it queries the answers at the children. -/
def node : Code :=
  .query (.comp run (.comp (.oracle 1) (.comp (pair 1) (.comp .succ .succ))))

/-- What the parameter `x` has to contain, if `i` and `j` are indices of `leaf` and `node`. -/
structure Table.Coded (T : Table) (i j : ℕ) (x : ℕ → ℕ) : Prop where
  index (s : ℕ) : x (productPair 0 s) = if (T.label s).isSome then i else j
  label (s : ℕ) : x (productPair 1 s) = (T.label s).getD 0
  child (s n : ℕ) : x (productPair (n + 2) s) = T.child s n

theorem Table.exists_coded (T : Table) (i j : ℕ) : ∃ x, T.Coded i j x := by
  let c : ℕ × ℕ → ℕ := fun q => productPair q.1 q.2
  have hc : Function.Injective c := fun _ _ h =>
    Prod.ext (productPair_inj h).1 (productPair_inj h).2
  let g : ℕ × ℕ → ℕ
    | (0, s) => if (T.label s).isSome then i else j
    | (1, s) => (T.label s).getD 0
    | (n + 2, s) => T.child s n
  have h (q : ℕ × ℕ) : g (Function.invFun c (c q)) = g q := by
    rw [Function.leftInverse_invFun hc q]
  exact ⟨g ∘ Function.invFun c, fun s => h (0, s), fun s => h (1, s), fun s n => h (n + 2, s)⟩

theorem eval_run {T : Table} {i j : ℕ} {x : ℕ → ℕ} (hx : T.Coded i j x) (hi : D i = leaf)
    (hj : D j = node) (a : ℕ → ℕ) {s : ℕ} (h : T.Yields u s v) (l : List ℕ) :
    Eval D (obj u) (args a x) run (s :: l) (obj v a) := by
  have look {k t : ℕ} {l : List ℕ} (h : l[k]? = some t) {f : Code} {m : ℕ}
      (hf : Eval D (obj u) (args a x) f l m) :
      Eval D (obj u) (args a x) (.comp (.oracle 1) (.comp (pair k) f)) l
        (x (productPair m t)) :=
    .comp _ _ _ _ _ (.comp _ _ _ m _ hf (eval_pair h m)) (.oracle 1 _ _)
  have start {s e : ℕ} {l : List ℕ} {r : ℕ} (he : x (productPair 0 s) = e)
      (h : Eval D (obj u) (args a x) (D e) (s :: l) r) :
      Eval D (obj u) (args a x) run (s :: l) r := by
    refine .comp _ _ _ e _ ?_ (.univ _ _ _ h)
    rw [← he]
    exact look rfl (.const 0 _)
  induction h generalizing l with
  | leaf s m h =>
    refine start (e := i) (by rw [hx.index, h]; rfl) ?_
    rw [hi]
    have hm : x (productPair 1 s) = m := by rw [hx.label, h]; rfl
    refine .comp _ _ _ (a m) _ (.comp _ _ _ m _ ?_ (.oracle 0 m _)) ?_
    · rw [← hm]; exact look rfl (.const 1 _)
    · have sign (b : ℕ) (t : List ℕ) : Eval D (obj u) (args a x) (.prec (.const 0) (.const 1))
          (b :: t) (if b = 0 then 0 else 1) := by
        induction b with
        | zero => exact .zero _ _ _ _ (.const 0 _)
        | succ b ih => exact .step _ _ _ _ _ _ ih (.const 1 _)
      have e : obj (pure m : UF) a = if a m = 0 then 0 else 1 := by simp [obj]
      rw [e]
      exact sign _ _
  | node s r f h e _ ih =>
    refine start (e := j) (by rw [hx.index, h]; rfl) ?_
    rw [hj]
    have hr : obj r a = obj u fun n => obj (f n) a := by
      have : {n | obj (f n) a = 0} = {n | {k | a k = 0} ∈ f n} := by ext n; simp [obj]
      unfold obj at this ⊢
      rw [this, e]
    rw [hr]
    refine .query _ _ _ fun n => ?_
    refine .comp _ _ _ (T.child s n) _ ?_ (ih n _)
    rw [← hx.child]
    exact look rfl (.comp _ _ _ (n + 1) _ (.succ _ _) (.succ _ _))

/-! ## The two directions together -/

/-- Generated ultrafilters are Kleene reducible, if the decoder lists `leaf` and `node`. -/
theorem reducible_of_generated (hl : leaf ∈ range D) (hn : node ∈ range D)
    (h : Generated u v) : Reducible D v u := by
  obtain ⟨T, s, hs⟩ := exists_table h
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hn
  obtain ⟨x, hx⟩ := T.exists_coded i j
  exact ⟨.comp run (.const s), x, fun a => .comp _ _ _ s _ (.const s _) (eval_run hx hi hj a hs _)⟩

/-- **Blass's conjecture.** Let `D` list all programs. The free ultrafilters that are Kleene
reducible to a selective ultrafilter `u` are exactly the members of the closure of `u`. -/
theorem reducible_iff_closure (hD : Function.Surjective D) (hu : IsSelective u) (hv : Free v) :
    Reducible D v u ↔ Closure u v :=
  ⟨reasonable_conjecture hu hv, fun h =>
    reducible_of_generated (hD leaf) (hD node) ((closure_iff hu.1).1 h).1⟩

/-- Equivalently, they are the free ultrafilters generated from the principal ones
by limits along `u`. -/
theorem reducible_iff_generated (hD : Function.Surjective D) (hu : IsSelective u) (hv : Free v) :
    Reducible D v u ↔ Generated u v :=
  ⟨fun h => (generated hu hv h).1, reducible_of_generated (hD leaf) (hD node)⟩

/-- A P-point is Kleene reducible to a selective ultrafilter `u` if and only if it is the image
of `u` under a permutation of `ω`. Blass proves this for selective `v` in Section 4. -/
theorem ppoint_reducible_iff (hu : IsSelective u) (hv : PPoint v) :
    Reducible D v u ↔ ∃ π : Equiv.Perm ℕ, v = u.map π := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := (generated hu hv.1 h).1.eq_map hv
    obtain ⟨X, hX, ⟨k, hk⟩ | hi⟩ := hu.selects.2 f
    · exact absurd (show f ⁻¹' {k} ∈ u from mem_of_superset hX hk) (hv.1 k)
    · exact exists_perm hu.1 hX hi
  · rintro ⟨π, rfl⟩
    exact reducible_map u π

/-- For a selective oracle and a free target, Kleene reducibility with a real parameter
coincides with the continuous gamified Katětov order whenever the decoder is surjective. -/
theorem reducible_iff_gamifiedKatetov (hD : Function.Surjective D) (hu : IsSelective u)
    (hv : Free v) : Reducible D v u ↔ GamifiedKatetov v u :=
  (reducible_iff_generated hD hu hv).trans gamifiedKatetov_iff.symm

/-- There is a decoder that lists all programs. -/
theorem exists_surjective_decoder : ∃ D : ℕ → Code, Function.Surjective D :=
  have : Nonempty Code := ⟨.succ⟩
  exists_surjective_nat Code

end Idempotent_Ultrafilters.Kleene
