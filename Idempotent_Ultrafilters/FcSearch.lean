module

public import Idempotent_Ultrafilters.FcDetect

/-!
# A syntactic derivation of search from freeness

The choice matrix is a single implication between numerical equations.
Its antecedent queries the functional on a combinator-defined numerical
recursion. The formal derivation uses neither numerical choice nor
abstraction over the functional parameter.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

open Term

namespace Search

variable {Γ : Ctx} {H : List (Form Γ)}

def matrix (u : Var Γ F) : Form (N::R::Γ) :=
  .imp (detected (.there (.there u)) (.there .here))
    (isZero (atNum (.var (.there .here)) (.var .here)))

theorem matrix_qf (u : Var Γ F) : QF (matrix u) := .imp (.eq _ _) (.eq _ _)

def selected (u m : Var Γ F) : Form Γ :=
  .all R (.imp (detected (.there u) .here)
    (isZero (atNum (.var .here) (atFun (.var (.there m)) (.var .here)))))

def searches (m : Var Γ F) : Form Γ :=
  .all R (.imp (hasZero .here)
    (isZero (atNum (.var .here) (atFun (.var (.there m)) (.var .here)))))

variable {rules : ArithmeticRules}

def tracks (u : Var Γ F) : Form Γ :=
  .all R ((detected (.there u) .here).iff (hasZero .here))

theorem tracked (u : Var Γ F) (v : Var Γ R) (h : tracks u ∈ H) :
    Proof false H ((detected u v).iff (hasZero v)) rules :=
  .spec (.var v) (.hyp h)

theorem selection (u : Var Γ F) (h : tracks u ∈ H) :
    Proof false H (.ex F (selected (.there u) .here)) rules := by
  have ht : Proof false H (.all R (.ex N (matrix u))) rules := by
    apply Proof.gen
    have hr : tracks (.there (s := R) u) ∈ up H R := List.mem_map.mpr ⟨_,h,rfl⟩
    exact total .here (tracked _ _ hr).left
  exact .mp (.ac (matrix u) (.inr (matrix_qf _))) ht

theorem correctness (u m : Var Γ F) (hu : tracks u ∈ H)
    (hs : selected u m ∈ H) : Proof false H (searches m) rules := by
  apply Proof.gen
  have hu' : tracks (.there (s := R) u) ∈ up H R := List.mem_map.mpr ⟨_,hu,rfl⟩
  have hs' : selected (.there (s := R) u) (.there m) ∈ up H R := List.mem_map.mpr ⟨_,hs,rfl⟩
  have he := (tracked (rules := rules) _ .here hu').right
  have hn := Proof.spec (.var .here) (Proof.hyp (rules := rules) (full := false) hs')
  exact .intro (.mp hn.add (.mp he.add first))

theorem from_tracking (u : Var Γ F) (h : Proof false H (tracks u) rules) :
    Proof false H (.ex F (searches .here)) rules := by
  refine .mp (.intro ?_) h
  have hf : tracks (.there (s := F) u) ∈ up (tracks u::H) F :=
    List.mem_map.mpr ⟨_,List.mem_cons_self ..,rfl⟩
  apply Proof.obtain (selection u (List.mem_cons_self ..))
  apply Proof.witness (.var .here)
  exact correctness (.there u) .here (List.mem_cons_of_mem _ hf) (List.mem_cons_self ..)

theorem exists_search (u : Var Γ F) (h : clauses u ∈ H) :
    Proves H (.ex F (searches .here)) := by
  apply from_tracking u
  apply Proof.gen
  exact detect_iff (u := .there u) (List.mem_map.mpr ⟨_,h,rfl⟩) .here

theorem searches_iff (μ : Val F) :
    (searches .here).holds (push μ emptyEnv) ↔ recursiveReals.Searches μ := Iff.rfl

theorem clauses_iff (u : Val F) :
    (clauses .here).holds (push u emptyEnv) ↔
      (∀ f : recursiveReals.Real, u f = (0:ℕ) ∨ u (recursiveReals.bar f) = (0:ℕ)) ∧
      ∀ f : recursiveReals.Real, u f = (0:ℕ) → ∀ n, ∃ i > n, f.val i = 0 := by
  refine and_congr (forall_congr' fun f : Val R => Form.holds_or _ _ _) ?_
  constructor
  · intro h f hf n
    obtain ⟨i,hi,he⟩ := h f hf n
    exact ⟨i,lt_of_not_ge (fun h' => hi (Nat.sub_eq_zero_of_le h')),he⟩
  · intro h f hf n
    obtain ⟨i,hi,he⟩ := h f hf n
    exact ⟨i,fun e => not_le_of_gt hi (Nat.sub_eq_zero_iff_le.mp e),he⟩

end Search

def searchSentence : Form [] :=
  .all F (.imp (free (.var .here)) (.ex F (Search.searches .here)))

/-- The complementary decision and unboundedness clauses alone suffice. -/
theorem two_clauses_imply_search : Proves (Γ := []) []
    (.all F (.imp (Search.clauses .here) (.ex F (Search.searches .here)))) :=
  .gen (.intro (Search.exists_search .here (List.mem_cons_self ..)))

/-- A proof in the matrix-restricted system. -/
theorem free_implies_search : Proves [] searchSentence := by
  apply Proof.gen
  apply Proof.intro
  have h : Proves [free (.var (.here (Γ := [])))] (Search.clauses .here) :=
    Search.of_free first
  exact .mp (.intro (Search.exists_search .here (List.mem_cons_self ..))) h

theorem search_sentence_iff : searchSentence.holds emptyEnv ↔
    ∀ u : recursiveReals.Functional, recursiveReals.FreeUF u →
      ∃ μ, recursiveReals.Searches μ :=
  forall_congr' fun u : Val F => imp_congr (free_iff (.var .here) (push u emptyEnv)) Iff.rfl

end Idempotent_Ultrafilters.Higher.Fc
