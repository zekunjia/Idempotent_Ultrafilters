module

public import Idempotent_Ultrafilters.WeakGraphCore
public import Idempotent_Ultrafilters.WeakModelsCompact
public import Idempotent_Ultrafilters.ArithmeticBaireProof
public import Idempotent_Ultrafilters.LambdaCommonNumbers

/-! # Weak arithmetic frames for the recursion-only lambda calculus

The interpretation of primitive symbols has to agree with the chosen
programs even at nonstandard arguments. We impose pointwise aliases
during the diagram construction. Only finitely many occur in the
resulting proof; after expansion each is proved by reflexivity.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin

open PRCode (Vocabulary)

variable {V : Vocabulary} {C : Chain .recursion} {Γ : Ctx}

namespace AliasBackground

/-- Universally closed pointwise identifications with expanded terms. -/
inductive Alias (V : Vocabulary) : {Γ : Ctx} → Form Γ → Prop where
  | point {Γ : Ctx} (t : Term Γ N) : Alias V (.eq t (t.expand V.expansion))
  | all {Γ : Ctx} {p : Form (N :: Γ)} : Alias V p → Alias V (.all N p)

theorem Alias.reflexive {q : Form Γ} (h : Alias V q) :
    Bare [] (q.expand V.expansion) := by
  induction h with
  | point t =>
    rw [Form.expand,Term.expand_of_unindexed _ (Term.expand_unindexed _ _)]
    exact Proof.refl (t.expand V.expansion)
  | all _ ih => exact .gen ih

theorem eliminate {H : List (Form [])} {p : Form []} (h : ∀ q ∈ H, Alias V q)
    (d : Bare H p) : Bare [] (p.expand V.expansion) := by
  have e := d.expand V.expansion
  clear d
  induction H with
  | nil => exact e
  | cons q H ih =>
    obtain ⟨g,k⟩ := List.forall_mem_cons.mp h
    exact ih k (PRCode.Vocabulary.discharge e g.reflexive)

theorem implements {e : Assignment C.tower []} (h : ∀ q, Alias V q → C.Holds e q) :
    V.Implements C.frameCarrier C.programs where
  zero := rfl
  succ := rfl
  unary p := by
    funext x
    obtain ⟨a,rfl⟩ := embed_surjective C N x
    have u := h _ (.all (.point (.app (.prim p) (.var .zero))))
    have v := Chain.holds_eq.mp (Chain.holds_all.mp u a)
    rw [V.expanded_unary] at v
    exact v
  binary p := by
    funext x y
    obtain ⟨a,rfl⟩ := embed_surjective C N x
    obtain ⟨b,rfl⟩ := embed_surjective C N y
    have u := h _ (.all (.all (.point (.app (.app (.bin p) (.var (.succ .zero))) (.var .zero)))))
    have v := Chain.holds_eq.mp (Chain.holds_all.mp (Chain.holds_all.mp u a) b)
    rw [V.expanded_binary] at v
    exact v

end AliasBackground

noncomputable def Chain.weak (d : V.Implements C.frameCarrier C.programs)
    (k : V.Core) (v : C.Framed false) (a : v.model.Projects) : Frame.Weak v.model :=
  ⟨V,C.programs,d,k,C.programs_arithmetic,fun h => C.represent (Chain.programs_poly h),a⟩

/-- Only the truth-set hypothesis remains after program expansion. -/
theorem prove_weak (k : V.TreeOps) (l : V.DomainOps) {p : Form []}
    (a : ∀ (C : Chain .recursion) (v : C.Framed false)
      [v.model.SyntaxLaws] [Frame.VarTree.Laws v.model] [v.model.DomainLaws],
      Frame.Weak v.model → v.model.SatAll → C.Holds C.emptyAssignment p) :
    Bare [truthSets.expand V.expansion] (p.expand V.expansion) := by
  suffices g : Bare [] ((Form.imp truthSets p).expand V.expansion) from
    Proof.mp g.add first
  refine Exists.elim (AliasBackground.complete (rules := .recursion)
    (T := AliasBackground.Alias V) (p := .imp truthSets p) ?_)
    (fun _ h => AliasBackground.eliminate h.1 h.2)
  intro C e h
  have he : @e = @C.emptyAssignment := by funext t x; cases x
  subst e
  have d := AliasBackground.implements h
  apply Chain.holds_imp.mpr
  intro t
  have b := d.base_tests k.toWordOps C.programs_arithmetic
  let v := Chain.basicLaws b
  let _ : v.model.SyntaxLaws := Chain.basicSyntax b
    (d.syntax_tests k.toSyntaxOps C.programs_arithmetic)
  let _ : Frame.VarTree.Laws v.model := ⟨fun _ => d.tree_tests k C.programs_arithmetic⟩
  let _ : v.model.DomainLaws := ⟨fun _ => d.domain_tests l C.programs_arithmetic⟩
  have s := v.holds_truthSets.mp t
  exact a C v (C.weak d k.toCore v ⟨v.model.project_of_sat s⟩) s

/-- For local sentences the fixed vocabulary yields both the strict
three-sort and the combinatory versions. -/
theorem BaireScheme.derived_weak {p : Form []} (lp : Low.LocalForm p)
    (a : ∀ (C : Chain .recursion) (v : C.Framed false)
      [v.model.SyntaxLaws] [Frame.VarTree.Laws v.model] [v.model.DomainLaws],
      Frame.Weak v.model → v.model.SatAll → C.Holds C.emptyAssignment p) :
    Derived truthSets p :=
  translate lp Low.truthSets_local
    (prove_weak PRCode.Vocabulary.labels_tree PRCode.Vocabulary.labels_query.toDomainOps a)

end Idempotent_Ultrafilters.Higher.Lambda.Henkin
