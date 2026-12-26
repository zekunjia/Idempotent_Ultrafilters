module

public import Idempotent_Ultrafilters.LambdaDetect
public import Idempotent_Ultrafilters.LambdaCompile
public import Idempotent_Ultrafilters.LambdaSound

/-!
# A syntactic derivation of search from freeness

The choice matrix is a single implication between numerical equations.
Its antecedent queries a free functional on a signal computed by
numerical recursion. Only quantifier-free choice from type one to
type zero is used in this derivation.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda

open Term Arith

namespace Search

variable {Γ : Ctx} {H : List (Form Γ)}

def matrix (u : Var Γ F) : Form (N::R::Γ) :=
  .imp (detected (.succ (.succ u)) (.succ .zero))
    (isZero (app (.var (.succ .zero)) (.var .zero)))

theorem matrix_qf (u : Var Γ F) : QF (matrix u) := .imp (.eq _ _) (.eq _ _)

def selected (u m : Var Γ F) : Form Γ :=
  .all R (.imp (detected (.succ u) .zero)
    (isZero (app (.var .zero) (app (.var (.succ m)) (.var .zero)))))

def searches (m : Var Γ F) : Form Γ :=
  .all R (.imp (hasZero .zero)
    (isZero (app (.var .zero) (app (.var (.succ m)) (.var .zero)))))

variable {rules : ArithmeticRules}

def tracks (u : Var Γ F) : Form Γ :=
  .all R ((detected (.succ u) .zero).iff (hasZero .zero))

theorem tracked (u : Var Γ F) (v : Var Γ R) (h : tracks u ∈ H) :
    Proof false H ((detected u v).iff (hasZero v)) rules :=
  .spec (.var v) (.hyp h)

theorem selection (u : Var Γ F) (h : tracks u ∈ H) :
    Proof false H (.ex F (selected (.succ u) .zero)) rules := by
  have ht : Proof false H (.all R (.ex N (matrix u))) rules := by
    apply Proof.gen
    have hr : tracks (.succ (τ := R) u) ∈ up H R := List.mem_map.mpr ⟨_,h,rfl⟩
    exact total .zero (tracked _ _ hr).left
  exact .mp (.ac (matrix u) (matrix_qf _).numerical (.inr ⟨rfl,matrix_qf _⟩)) ht

theorem correctness (u m : Var Γ F) (hu : tracks u ∈ H)
    (hs : selected u m ∈ H) : Proof false H (searches m) rules := by
  apply Proof.gen
  have hu' : tracks (.succ (τ := R) u) ∈ up H R := List.mem_map.mpr ⟨_,hu,rfl⟩
  have hs' : selected (.succ (τ := R) u) (.succ m) ∈ up H R := List.mem_map.mpr ⟨_,hs,rfl⟩
  have he := (tracked (rules := rules) _ .zero hu').right
  have hn := Proof.spec (.var .zero) (Proof.hyp (rules := rules) (full := false) hs')
  exact .intro (.mp hn.add (.mp he.add first))

theorem from_tracking (u : Var Γ F) (h : Proof false H (tracks u) rules) :
    Proof false H (.ex F (searches .zero)) rules := by
  refine .mp (.intro ?_) h
  have hf : tracks (.succ (τ := F) u) ∈ up (tracks u::H) F :=
    List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩
  apply Proof.obtain (selection u (List.mem_cons_self ..))
  apply Proof.witness (.var .zero)
  exact correctness (.succ u) .zero (List.mem_cons_of_mem _ hf) (List.mem_cons_self ..)

theorem exists_search (u : Var Γ F) (h : clauses u ∈ H) :
    Proves H (.ex F (searches .zero)) := by
  apply from_tracking u
  apply Proof.gen
  exact detect_iff (u := .succ u) (List.mem_map.mpr ⟨_,h,rfl⟩) .zero

theorem searches_iff (μ : F.den) :
    (searches (Γ := [F]) .zero).holds ((),μ) ↔ Searches μ := Iff.rfl

theorem clauses_iff (u : F.den) :
    (clauses (Γ := [F]) .zero).holds ((),u) ↔
      (∀ f : R.den, u f = 0 ∨ u (barMap f) = 0) ∧
      ∀ f : R.den, u f = 0 → ∀ n : ℕ, ∃ i > n, f i = 0 := by
  refine and_congr (forall_congr' fun f : R.den => ?_) ?_
  · let x : Term [R,F] R := .var .zero
    let U : Term [R,F] F := .var (.succ .zero)
    apply (Form.holds_or (mem U x) (mem U (bar x)) (((),u),f)).trans
    change (u f = 0 ∨ u ((bar x).interp (((),u),f)) = 0) ↔ _
    rw [bar_interp x (((),u),f)]
    exact Iff.rfl
  constructor
  · intro h f hf n
    obtain ⟨i,hi,he⟩ := h f hf n
    exact ⟨i,lt_of_not_ge (fun h' => hi (Nat.sub_eq_zero_of_le h')),he⟩
  · intro h f hf n
    obtain ⟨i,hi,he⟩ := h f hf n
    exact ⟨i,fun e => not_le_of_gt hi (Nat.sub_eq_zero_iff_le.mp e),he⟩

end Search

def searchSentence : Form [] :=
  .all F (.imp (free (.var .zero)) (.ex F (Search.searches .zero)))

/-- The complementary decision and unboundedness clauses alone suffice. -/
theorem two_clauses_imply_search : Proves (Γ := []) []
    (.all F (.imp (Search.clauses .zero) (.ex F (Search.searches .zero)))) :=
  .gen (.intro (Search.exists_search .zero (List.mem_cons_self ..)))

/-- A proof in the matrix-restricted system. -/
theorem free_implies_search : Proves [] searchSentence := by
  apply Proof.gen
  apply Proof.intro
  have h : Proves [free (.var (.zero (Γ := [])))] (Search.clauses .zero) :=
    Search.of_free first
  exact .mp (.intro (Search.exists_search .zero (List.mem_cons_self ..))) h

theorem search_sentence_iff : searchSentence.holds () ↔
    ∀ u : F.den, arithmetic.FreeUF (asFunctional u) → ∃ μ : F.den, Searches μ :=
  forall_congr' fun u : F.den =>
    imp_congr (free_iff (Γ := [F]) (.var .zero) ((),u)) Iff.rfl

theorem has_search : ∃ μ : F.den, Searches μ := by
  obtain ⟨u,hu⟩ := has_free
  exact sound free_implies_search u hu

end Idempotent_Ultrafilters.Higher.Lambda
