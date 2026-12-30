module

public import Idempotent_Ultrafilters.ArithmeticWeakProof

/-!
# Transfer of arbitrary-arity elementary schemes to both low-sort calculi

Only quantified sorts are restricted. Numerical primitives appearing
inside the matrix need not be unary or binary.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak

open IntoLambda Programs PRCode.Vocabulary

variable {Γ Δ : Ctx}

def projectionMatrix : Form [N,R] :=
  .ex N (lookup (.var (.there (.there .here))) (.var (.there .here)) (.var .here))

theorem projection_arithmetic : Elementary projectionMatrix :=
  .ex (.eq (.app (.var _) (.app (.app .prim (.var _)) (.var _))) (.num _))

/-- The projection hypothesis is the zero-set consequence of a single
ordinary arithmetic comprehension instance, with no induction added. -/
def instanceCA : Form [] := universal (SmallSearch.comprehension projectionMatrix)

theorem projection_of_CA : BasicProof [instanceCA] projection := by
  apply Henkin.complete
  intro C e h
  have a := h instanceCA (by simp)
  rw [instanceCA,universal,universal,Chain.holds_all] at a
  rw [projection,Chain.holds_all]
  intro f
  obtain ⟨x,hx⟩ := Chain.holds_ex.mp (a f)
  exact Chain.holds_ex.mpr ⟨x,(Chain.holds_and.mp hx).2⟩

theorem from_CA {H : List (Form [])} {p : Form []}
    (d : BasicProof (projection :: H) p) : BasicProof (instanceCA :: H) p :=
  .mp (Proof.intro d).add (projection_of_CA.mono (by simp))

def Parameters (Γ : Ctx) := ∀ {σ}, Var Γ σ → Lambda.Small (Degree.embed σ)

noncomputable abbrev Parameters.grounded (a : Parameters Γ) : Grounded Γ := by
  intro σ x
  apply Classical.choice
  rcases a x with e | e | e
  · rw [show σ = N from Degree.embed_injective e]
    exact ⟨inferInstance⟩
  · rw [show σ = R from Degree.embed_injective e]
    exact ⟨inferInstance⟩
  · rw [show σ = F from Degree.embed_injective e]
    exact ⟨inferInstance⟩

private theorem sn : Lambda.Small (Degree.embed N) := .inl rfl
private theorem sr : Lambda.Small (Degree.embed R) := .inr (.inl rfl)

private theorem small_eq {Θ : Lambda.Ctx} (x y : Lambda.Term Θ (Degree.embed N)) :
    Lambda.Low.LocalForm (Lambda.Equal (Degree.embed N) x y) :=
  Lambda.Low.equal_local sn x y

theorem small_subst {p : Form Γ} (a : Elementary p) (ρ : Sub Γ Δ) :
    Lambda.Low.LocalForm (formula (p.subst ρ)) := by
  induction a generalizing Δ with
  | eq => exact small_eq _ _
  | bot => trivial
  | imp _ _ i j | and _ _ i j => exact ⟨i ρ,j ρ⟩
  | ex _ i | all _ i => exact ⟨sn,i (lift ρ)⟩

theorem small_closed {p : Form Γ} (l : Parameters Γ)
    (d : Lambda.Low.LocalForm (formula p)) :
    Lambda.Low.LocalForm (formula (universal p)) := by
  induction Γ with
  | nil => exact d
  | cons t _ ih =>
    exact ih (p := .all t p) (fun v => l v.there) ⟨l .here,d⟩

theorem small_update {p : Form (N::R::R::Γ)} (a : Elementary p) :
    Lambda.Low.LocalForm (formula (Row.statement p)) := by
  have e := small_subst a Row.replaceRow
  simp only [Row.statement,bit,lookup,isZero,Form.iff,formula,Lambda.Low.LocalForm,
    small_eq,sn,sr,e,true_and]

theorem small_code {p : Form (N::R::Γ)} (a : Elementary p) :
    Lambda.Low.LocalForm (formula (statement p)) := by
  have e := small_subst a insert
  simp only [statement,bit,upwards,dense,separate,initial,sound,hits,VarTree.wordAt,
    SatSyntax.less,Form.neg,Form.or,lookup,isZero,formula,Lambda.Low.LocalForm,
    small_eq,sn,sr,e,true_and]

def Transferred (q p : Form []) :=
  Lambda.Strict.Derive [] (Lambda.Strict.translate (formula (.imp q p))) ∧
    Lambda.SK.Derive [] (Lambda.SK.translate (formula (.imp q p)))

theorem transfer {H : List (Form [])} {p q : Form []} (m : ∀ r ∈ H, Scheme machines r)
    (d : BasicProof (q :: H) p) (lq : Lambda.Low.LocalForm (formula q))
    (lp : Lambda.Low.LocalForm (formula p)) : Transferred q p := by
  have h : Programs.Proves machines (.imp q p) := ⟨H,m,.intro d⟩
  have l : Lambda.Low.LocalForm (formula (.imp q p)) := ⟨lq,lp⟩
  exact ⟨Lambda.Strict.normalize
    (Lambda.Low.conserve (by simp) (by simp) l (IntoLambda.eliminate h)),IntoLambda.subsystem h⟩

/-- The initial real and the step can use arbitrary additional parameters. -/
theorem iteration {p : Form (N::R::R::Γ)} (a : Elementary p) (l : Parameters Γ) :
    Transferred truthSets (universal (Row.statement p)) := by
  obtain ⟨_,_,m,_,_,_,r⟩ := common
  exact transfer m.definitions (r l.grounded a) visible_truth (small_closed l (small_update a))

theorem tuples {k : ℕ} {p : Form (slots k (R::Γ))} (a : Elementary p) (l : Parameters Γ) :
    Transferred projection (universal (statement (reduce k p))) := by
  obtain ⟨_,_,m,_,s,_⟩ := common
  exact transfer m.definitions (s.tuple_codes a l.grounded) visible_projection
    (small_closed l (small_code (reduced a)))

theorem empty_tuple {p : Form (R::Γ)} (a : Elementary p) (l : Parameters Γ) :
    Transferred projection (universal (statement (p.wk (u := N)))) := by
  obtain ⟨_,_,m,_,s,_⟩ := common
  exact transfer m.definitions (s.no_index a l.grounded) visible_projection
    (small_closed l (small_code (elementary_subst a (fun v => .var v.there))))

end Idempotent_Ultrafilters.Higher.Fc.Henkin.BaireScheme.Weak
