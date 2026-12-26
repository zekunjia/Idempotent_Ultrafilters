module

public import Idempotent_Ultrafilters.FcProgramInduction
public import Idempotent_Ultrafilters.ProgramJoint
public import Idempotent_Ultrafilters.FcElementaryQueries
public import Idempotent_Ultrafilters.FcElementaryTrees
public import Idempotent_Ultrafilters.FcSatNegative

/-! # Finite elementary proofs from program equations

A single finite stock of equations suffices for all the numerical
lemmas below and both positive conclusions. The recursive model of
the same equations witnesses the non-derivability of satisfaction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Programs

open Henkin
open PRCode (Vocabulary)
open Lambda.Henkin (FiniteTest Frame)
open Lambda.Henkin.Tables

variable {V : Vocabulary} {C : Chain .elementary} {H : List (Form [])}

theorem prove {p : Form []} (a : ∀ (C : Chain .elementary), Valid V (ops C) →
    C.Holds C.emptyAssignment p) : Proves V p := by
  apply complete
  intro C e d
  have he : @e = @Chain.emptyAssignment .elementary C := by
    funext σ v
    exact nomatch v
  subst e
  exact a C d

theorem finite_stock (L : List (Form [])) (a : ∀ p ∈ L, Proves V p) :
    ∃ H : List (Form []), (∀ q ∈ H, Scheme V q) ∧ ∀ p ∈ L, BasicProof H p := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons p L ih =>
    obtain ⟨d,ds⟩ := List.forall_mem_cons.mp a
    obtain ⟨H,m,b⟩ := d
    obtain ⟨J,n,c⟩ := ih ds
    exact ⟨H ++ J,List.forall_mem_append.mpr ⟨m,n⟩,List.forall_mem_cons.mpr
      ⟨b.mono (List.subset_append_left _ _),fun q e => (c q e).mono (List.subset_append_right _ _)⟩⟩

theorem Valid.base (d : Valid V (ops C)) (k : V.WordOps) : C.Holds C.emptyAssignment fcBase :=
  (holds_fcBase C).mpr (d.implements.base_tests k d.arithmetic)

theorem Valid.syntaxTests (d : Valid V (ops C)) (k : V.SyntaxOps) :
    C.Holds C.emptyAssignment fcSyntax :=
  (holds_fcSyntax C).mpr (d.implements.syntax_tests k d.arithmetic)

theorem Valid.tree (d : Valid V (ops C)) (k : V.TreeOps) : C.Holds C.emptyAssignment fcTree :=
  (holds_fcTree C).mpr (d.implements.tree_tests k d.arithmetic)

theorem Valid.domain (d : Valid V (ops C)) (k : V.DomainOps) :
    C.Holds C.emptyAssignment fcDomain :=
  (holds_fcDomain C).mpr (d.implements.domain_tests k d.arithmetic)

theorem Valid.odd (d : Valid V (ops C)) (k : V.QueryOps) :
    C.Holds C.emptyAssignment (FiniteTest.fc Frame.oddTest) :=
  (FiniteTest.holds_fc C _).mpr (d.implements.odd_test k d.arithmetic)

theorem bounded (k : V.TreeOps) : Proves V (.imp truthSets boundedTreeUniform) := by
  apply prove
  intro C d
  apply Chain.proof (Proof.intro (H := [fcBase,fcSyntax,fcTree])
    (p := truthSets) (q := boundedTreeUniform) (rules := .elementary) ?_)
  · simp only [List.forall_mem_cons]
    exact ⟨d.base k.toWordOps,d.syntaxTests k.toSyntaxOps,d.tree k,List.forall_mem_nil _⟩
  exact trees_from_finite_tests.mono (by intro q h; simp only [List.mem_cons] at *; tauto)

theorem queries (k : V.QueryOps) : Proves V codedQueries := by
  apply prove
  intro C d
  apply Chain.proof coded_queries_from_finite_tests
  simp only [List.forall_mem_cons]
  exact ⟨d.base k.toWordOps,d.syntaxTests k.toSyntaxOps,d.domain k.toDomainOps,d.odd k,
    List.forall_mem_nil _⟩

theorem no_sufficient (s : ∀ q ∈ H, Scheme V q) {full : Bool} {rules : ArithmeticRules}
    {p : Form []} (a : Proof full H (.imp p truthSets) rules) :
    ¬ Proof full H (consequence p) rules := by
  intro d
  have v : ∀ q ∈ H, q.holds emptyEnv := fun q hq => (s q hq).sound
  have hf := (free_iff (.var .here) (push (t := F) recursiveUF emptyEnv)).mpr recursiveUF_free
  exact satisfaction_false (a.sound emptyEnv v ((p.holds_wk (u := F) recursiveUF emptyEnv).mp
    (d.sound emptyEnv v recursiveUF hf)))

theorem no_truth (s : ∀ q ∈ H, Scheme V q) (full : Bool) (rules : ArithmeticRules) :
    ¬ Proof full H (consequence truthSets) rules :=
  no_sufficient s (.intro (.hyp (List.mem_cons_self ..)))

open PRCode.Vocabulary (joint joint_tree joint_query joint_syntax)

/-- No finite-test sentence is a premise. The same finite library of
direct defining equations is used in every derivation. -/
theorem joint_finite :
    ∃ H : List (Form []), (∀ q ∈ H, Scheme joint q) ∧
      BasicProof H fcBase ∧ BasicProof H fcSyntax ∧ BasicProof H fcTree ∧
      BasicProof H fcDomain ∧ BasicProof H (FiniteTest.fc Frame.oddTest) ∧
      BasicProof (truthSets :: H) boundedTreeUniform ∧ BasicProof H codedQueries ∧
      ∀ full rules, ¬ Proof full H (consequence truthSets) rules := by
  let L := [fcBase,fcSyntax,fcTree,fcDomain,FiniteTest.fc Frame.oddTest,
    Form.imp truthSets boundedTreeUniform,codedQueries]
  have a : ∀ q ∈ L, Proves joint q := by
    simp only [L,List.forall_mem_cons]
    exact ⟨prove (fun _ d => d.base joint_syntax.toWordOps),
      prove (fun _ d => d.syntaxTests joint_syntax),prove (fun _ d => d.tree joint_tree),
      prove (fun _ d => d.domain joint_query.toDomainOps),prove (fun _ d => d.odd joint_query),
      bounded joint_tree,queries joint_query,List.forall_mem_nil _⟩
  obtain ⟨H,s,w⟩ := finite_stock L a
  simp only [L,List.forall_mem_cons] at w
  obtain ⟨b,c,t,d,o,f,g,_⟩ := w
  exact ⟨H,s,b,c,t,d,o,.mp f.add first,g,no_truth s⟩

end Idempotent_Ultrafilters.Higher.Fc.Programs
