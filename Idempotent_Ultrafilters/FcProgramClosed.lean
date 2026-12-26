module

public import Idempotent_Ultrafilters.FcProgramTests

/-! # Closed finite program libraries for elementary combinator derivations -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Henkin
open PRCode (Vocabulary)
open Lambda.Henkin (Carrier FiniteTest Frame)
open Lambda.Henkin.Tables

variable {V : Vocabulary} {C : Chain .elementary} {H : List (Form [])}

noncomputable def lines (V : Vocabulary) (L : List FiniteTest) (extra : List Root) :=
  (stock V (alphabet L) extra).map fun r => equation V r.2

theorem lines_scheme (V : Vocabulary) (L : List FiniteTest) (extra : List Root)
    (q : Form []) (m : q ∈ lines V L extra) : Scheme V q := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
  exact ⟨_,r.2,rfl⟩

private theorem checked {heads : List Head} (e : Assignment C.tower [])
    (h : ∀ q, (∃ r : Line, Allowed heads r ∧ q = equation V r.2) → C.Holds e q) :
    Checked V (ops C) heads := by
  rintro ⟨n,r⟩ m x
  obtain ⟨d,a,b⟩ := from_close e (n := n)
    (.eq (lhs (terms _) r (params n)) (rhs V (terms _) r (params n)))
    (h _ ⟨⟨n,r⟩,m,rfl⟩) x
  rw [Chain.holds_eq,(val_maps C d).lhs,(val_maps C d).rhs] at a
  simpa only [b] using a

/-- A finite alphabet suffices even in nonstandard combinator chains.
The named symbols are exactly those read by the list of tests. -/
theorem closed_tests (L : List FiniteTest)
    (a : ∀ {D : Carrier} {M : PRCode.Model D.Num}, V.Implements D M → M.Arithmetic →
      ∀ t ∈ L, FiniteTest.Valid D t) :
    ∃ extra, BasicProof (lines V L extra) (FiniteTest.fcList L) := by
  let T := fun q => ∃ r : Line, Allowed (alphabet L) r ∧ q = equation V r.2
  obtain ⟨H,b,d⟩ := Background.complete (p := FiniteTest.fcList L) (T := T)
    (rules := .elementary) (by
      intro C e g
      have he : @e = @Chain.emptyAssignment .elementary C := by
        funext _ v
        exact nomatch v
      subst e
      have c : Checked V (ops C) (alphabet L) := checked C.emptyAssignment g
      have ar : (Valid.model c.valid).Arithmetic :=
        arithmetic_rewire (U := selected V (ops C)) c.valid
      exact (FiniteTest.holds_fcList C L).mpr (c.transfer C.carrier ar a))
  obtain ⟨extra,m⟩ := enlarge (heads := alphabet L)
    (equ := fun r => equation V r.2) b V
  exact ⟨extra,d.mono m⟩

open PRCode.Vocabulary (joint joint_tree joint_query joint_syntax)

noncomputable def suite : List FiniteTest :=
  (((Lambda.Henkin.Tables.tests ++ syntaxTests) ++ treeTests) ++ domainTests) ++ [Frame.oddTest]

theorem joint_suite {D : Carrier} {M : PRCode.Model D.Num}
    (d : joint.Implements D M) (a : M.Arithmetic) : ∀ t ∈ suite, FiniteTest.Valid D t := by
  simp only [suite,List.forall_mem_append,List.forall_mem_cons]
  exact ⟨⟨⟨⟨(valid_tests D).mpr (d.base_tests joint_syntax.toWordOps a),
    (valid_syntaxTests D).mpr (d.syntax_tests joint_syntax a)⟩,
    (valid_treeTests D).mpr (d.tree_tests joint_tree a)⟩,
    (valid_domainTests D).mpr (d.domain_tests joint_query.toDomainOps a)⟩,
    (d.odd_test joint_query a),List.forall_mem_nil _⟩

private theorem under {J : List (Form [])} {p : Form []} (d : BasicProof J p)
    (h : ∀ t ∈ J, BasicProof H t) : BasicProof H p := by
  apply Henkin.complete
  intro C e m
  exact Chain.proof d fun t b => Chain.proof (h t b) m

private theorem split_suite (a : BasicProof H (FiniteTest.fcList suite)) :
    BasicProof H fcBase ∧ BasicProof H fcSyntax ∧ BasicProof H fcTree ∧
    BasicProof H fcDomain ∧ BasicProof H (FiniteTest.fc Frame.oddTest) := by
  have h : ∀ p ∈ [fcBase,fcSyntax,fcTree,fcDomain,FiniteTest.fc Frame.oddTest],
      BasicProof H p := by
    intro p b
    apply Henkin.complete
    intro C e m
    have he : @e = @Chain.emptyAssignment .elementary C := by
      funext _ v
      exact nomatch v
    subst e
    have w := (FiniteTest.holds_fcList C suite).mp (Chain.proof a m)
    simp only [suite,List.forall_mem_append,List.forall_mem_cons] at w
    obtain ⟨⟨⟨⟨x,y⟩,z⟩,u⟩,v,_⟩ := w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl|rfl|rfl|rfl
    · exact (FiniteTest.holds_fcList C _).mpr x
    · exact (FiniteTest.holds_fcList C _).mpr y
    · exact (FiniteTest.holds_fcList C _).mpr z
    · exact (FiniteTest.holds_fcList C _).mpr u
    · exact (FiniteTest.holds_fc C _).mpr v
  simp only [List.forall_mem_cons] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem joint_closed :
    ∃ extra, let H := lines joint suite extra
             BasicProof H fcBase ∧ BasicProof H fcSyntax ∧ BasicProof H fcTree ∧
             BasicProof H fcDomain ∧ BasicProof H (FiniteTest.fc Frame.oddTest) ∧
             BasicProof (truthSets :: H) boundedTreeUniform ∧ BasicProof H codedQueries ∧
             ∀ full rules, ¬ Proof full H (consequence truthSets) rules := by
  obtain ⟨extra,a⟩ := closed_tests suite joint_suite
  obtain ⟨b,c,t,d,o⟩ := split_suite a
  refine ⟨extra,b,c,t,d,o,under trees_from_finite_tests ?_,
    under coded_queries_from_finite_tests ?_,no_truth (lines_scheme joint suite extra)⟩
  · simp only [List.forall_mem_cons]
    exact ⟨b.add,c.add,t.add,first,List.forall_mem_nil _⟩
  · simp only [List.forall_mem_cons]
    exact ⟨b,c,d,o,List.forall_mem_nil _⟩

end Idempotent_Ultrafilters.Higher.Fc.Programs
