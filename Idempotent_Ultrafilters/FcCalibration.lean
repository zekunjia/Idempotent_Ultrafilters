module

public import Idempotent_Ultrafilters.FcCalibrationSearch
public import Idempotent_Ultrafilters.FcRecursionOmega
public import Idempotent_Ultrafilters.FcFullTree
public import Idempotent_Ultrafilters.FcTrackedConclusion

/-!
# A single equational presentation for the combinator comparison

Freeness uses the strict order on numbers in every statement. The finite
library is closed under program definitions and uses a single choice of
implementations. Only the variable-height assertion needs satisfaction
as an additional hypothesis. The negative examples remain counterexamples
even if induction and the choice matrix are left unrestricted.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc

namespace Programs

open PRCode (Vocabulary)

noncomputable def presentation (V : Vocabulary) (heads : List Head) (extra : List Root) :=
  (stock V heads extra).map fun r => equation V r.2

theorem presentation_scheme (V : Vocabulary) (heads : List Head) (extra : List Root)
    (q : Form []) (hq : q ∈ presentation V heads extra) : Scheme V q := by
  obtain ⟨⟨n,r⟩,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨n,r,rfl⟩

private def aliases : {n : ℕ} → Rule n → List Head
  | _, .unary p => [.unary p]
  | _, .binary p => [.binary p]
  | _, _ => []

private theorem permitted {n : ℕ} (r : Rule n) {heads : List Head} (h : aliases r ⊆ heads) :
    Allowed heads ⟨n,r⟩ := by
  cases r with
  | unary p => exact .inr (List.mem_map.mpr ⟨.unary p,h (List.mem_singleton_self _),rfl⟩)
  | binary p => exact .inr (List.mem_map.mpr ⟨.binary p,h (List.mem_singleton_self _),rfl⟩)
  | _ => exact .inl trivial

/-- A finite collection of derivations from a program scheme has a common
finite presentation containing the definitions of all its subprograms. -/
theorem common_presentation {V : Vocabulary} (L : List (Form []))
    (a : ∀ p ∈ L, Proves V p) :
    ∃ heads extra, ∀ p ∈ L, BasicProof (presentation V heads extra) p := by
  obtain ⟨H,m,b⟩ := finite_stock L a
  have c (q : {q // q ∈ H}) : ∃ r : Line, q.val = equation V r.2 := by
    obtain ⟨n,r,e⟩ := m q.val q.property
    exact ⟨⟨n,r⟩,e⟩
  choose line he using c
  let heads := H.attach.flatMap fun q => aliases (line q).2
  have valid (q : Form []) (hq : q ∈ H) :
      ∃ r : Line, Allowed heads r ∧ q = equation V r.2 := by
    let t := (⟨q,hq⟩ : {q // q ∈ H})
    exact ⟨line t,permitted _ (fun _ e => List.mem_flatMap.mpr
      ⟨t,List.mem_attach _ _,e⟩),he t⟩
  obtain ⟨extra,sub⟩ := enlarge (equ := fun r => equation V r.2) valid V
  exact ⟨heads,extra,fun p hp => (b p hp).mono sub⟩

end Programs

namespace Calibration

open Programs Henkin
open PRCode.Vocabulary

theorem trees : machines.TreeOps :=
  ⟨machines_ops.toSyntaxOps,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ traced_tree.depth),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ traced_tree.child)⟩

theorem queries : machines.QueryOps :=
  ⟨machines_ops.toDomainOps,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ traced_query.joint)⟩

/-- One fixed elementary counterexample and one fixed external tree height
work uniformly against any collection of true numerical equations. -/
theorem negative :
    ∃ p : Form [R], Elementary p ∧ ∃ k : ℕ, ∀ H : List (Form []),
      (∀ q ∈ H, q.holds emptyEnv) → ∀ full rules,
      ¬ Proof full H (instanceArithmetic p) rules ∧ ¬ Proof full H (treeSentence k) rules := by
  obtain ⟨p,m,a⟩ := arithmetic_counterexample
  obtain ⟨k,t⟩ := tree_counterexample
  exact ⟨p,m,k,fun _ h _ _ => ⟨fun d => a (d.sound emptyEnv h),fun d => t (d.sound emptyEnv h)⟩⟩

structure Comparison (H : List (Form [])) : Prop where
  definitions : ∀ q ∈ H, Scheme machines q
  search : BasicProof H searchSentence
  arithmetic : ∃ p : Form [R], Elementary p ∧ ∀ full rules, ¬ Proof full H (instanceArithmetic p) rules
  fixedTree : ∃ k, ∀ full rules, ¬ Proof full H (treeSentence k) rules
  truth : ∀ full rules, ¬ Proof full H (consequence truthSets) rules
  variableTree : BasicProof (truthSets :: H) boundedTreeUniform
  codedQuery : BasicProof H codedQueries
  calibration : BasicProof H (truthSets.iff omegaJumps)
  comprehension : ∀ {Γ : Ctx}, Grounded Γ → ∀ {p : Form (N::Γ)}, Elementary p →
    BasicProof (truthSets :: H) (scheme p)

theorem comparison : ∃ heads extra, Comparison (presentation machines heads extra) := by
  let L := [Lambda.Henkin.Tables.fcBase,Lambda.Henkin.Tables.fcSyntax,
    searchSentence,Form.imp truthSets boundedTreeUniform,codedQueries,
    truthSets.iff omegaJumps]
  have a : ∀ p ∈ L, Programs.Proves machines p := by
    simp only [L,List.forall_mem_cons]
    exact ⟨Programs.prove (fun _ d => d.base trees.toWordOps),
      Programs.prove (fun _ d => d.syntaxTests trees.toSyntaxOps),Programs.search machines_ops.toCore,Programs.bounded trees,Programs.queries queries,
      recursion_omega,List.forall_mem_nil _⟩
  obtain ⟨heads,extra,b⟩ := common_presentation L a
  simp only [L,List.forall_mem_cons] at b
  obtain ⟨ba,sy,s,t,c,o,_⟩ := b
  have d := presentation_scheme machines heads extra
  obtain ⟨p,m,k,no⟩ := negative
  have n := no _ (fun q h => (d q h).sound)
  exact ⟨heads,extra,d,s,⟨p,m,fun x y => (n x y).1⟩,⟨k,fun x y => (n x y).2⟩,
    Programs.no_truth d,.mp t.add first,c,o,fun {_} g {_} h => scheme_of_derivations ba sy g h⟩

end Calibration

end Idempotent_Ultrafilters.Higher.Fc
