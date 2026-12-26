module

public import Idempotent_Ultrafilters.LambdaCommonFree
public import Idempotent_Ultrafilters.LambdaBareLowBinary
public import Idempotent_Ultrafilters.LambdaLowCoreInduction

/-! # Search, comprehension and induction with the common filter premise

The entire conclusion of each scheme, including the matrix and
substitutions under binders, is expanded using the same vocabulary as
the filter hypothesis.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.PRCode.Vocabulary

open Lambda Lambda.Henkin

variable {Γ : Ctx} {V : Vocabulary} (k : V.Core)

include k

theorem free_equiv (u : Var Γ F) :
    Bare [] (((free (.var u)).expand V.expansion).iff (CoreSearch.freeness u)) := by
  apply (allLogic .recursion).complete
  exact fun _ _ _ => Chain.holds_iff.mpr (expanded_free k u)

theorem free_equiv_low (ctx : ∀ σ ∈ Γ, Small σ) (u : Var Γ F) :
    Low.Derive .recursion []
      (((free (.var u)).expand V.expansion).iff (CoreSearch.freeness u)) :=
  Low.conserve ctx (by simp) (Low.LocalForm.iff ((Low.free_local _).expand _)
    (Low.freeness_local u)) (free_equiv k u)

theorem free_rule {u : Var Γ F} {q : Form Γ} (d : Bare [CoreSearch.freeness u] q) :
    Bare [(free (.var u)).expand V.expansion] q :=
  .mp (Proof.add (Proof.intro d)) (.mp (Proof.add (free_equiv k u).left) Lambda.first)

theorem free_rule_low (ctx : ∀ σ ∈ Γ, Small σ) {u : Var Γ F} {q : Form Γ}
    (d : Low.Derive .recursion [CoreSearch.freeness u] q) :
    Low.Derive .recursion [(free (.var u)).expand V.expansion] q :=
  .mp (Low.Derive.add (.intro d)) (.mp (Low.Derive.add (.left (free_equiv_low k ctx u)))
    Low.Derive.first)

theorem search_derivation : Bare [] (searchSentence.expand V.expansion) := by
  apply Proof.gen
  apply Proof.intro
  apply free_rule k
  exact .mp (.intro (CoreSearch.search .zero (List.mem_cons_self ..))) (.left Lambda.first)

theorem search_low : Low.Derive .recursion [] (searchSentence.expand V.expansion) :=
  Low.conserve (by simp) (by simp) (Low.searchSentence_local.expand V.expansion)
    (search_derivation k)

theorem under_free {u : Var Γ F} {q : Form Γ} (d : Bare [CoreSearch.freeness u] q) :
    Bare [(free (.var u)).expand V.expansion] (q.expand V.expansion) := by
  apply free_rule k
  have a := d.expand V.expansion
  rwa [List.map_singleton,Form.expand_of_unindexed _ (CoreSearch.freeness_unindexed _)] at a

variable (u : Var Γ F) {p : Form (N::Γ)} (hp : Numerical p)
include hp

theorem comprehension_derivation :
    Bare [(free (.var u)).expand V.expansion] ((CA p).expand V.expansion) :=
  under_free k (CoreSearch.free_comprehension (u := u) Lambda.first hp)

theorem binary_derivation :
    Bare [(free (.var u)).expand V.expansion] ((binaryCA p).expand V.expansion) :=
  under_free k (binary_comprehension u hp)

theorem induction_derivation :
    Bare [(free (.var u)).expand V.expansion] ((inductionScheme p).expand V.expansion) :=
  under_free k (CoreSearch.free_induction (u := u) Lambda.first hp)

omit k hp in
private theorem insert_expand (L : Expansion) (p : Form (N::Γ)) :
    (insertAt R p).expand L = insertAt R (p.expand L) := by
  rw [insertAt,Form.expand_subst,Subst.expand_lift]
  rfl

omit k hp in
theorem expand_CA (L : Expansion) (p : Form (N::Γ)) :
    (CA p).expand L = CA (p.expand L) := by
  simp only [CA,Form.iff,Form.expand,insert_expand]
  rfl

omit k hp in
theorem expand_binaryCA (L : Expansion) (p : Form (N::Γ)) :
    (binaryCA p).expand L = binaryCA (p.expand L) := by
  simp only [binaryCA,Form.iff,Form.expand,insert_expand]
  rfl

omit k hp in
theorem expand_induction (L : Expansion) (p : Form (N::Γ)) :
    (inductionScheme p).expand L = inductionScheme (p.expand L) := by
  simp only [inductionScheme,Form.expand,Form.expand_inst,Form.expand_advance,Term.expand]

variable (ctx : ∀ σ ∈ Γ, Small σ)
include ctx

theorem comprehension_low :
    Low.Derive .recursion [(free (.var u)).expand V.expansion] ((CA p).expand V.expansion) := by
  rw [expand_CA]
  exact free_rule_low k ctx (Low.bare_comprehension ctx u (hp.expand _))

theorem binary_low :
    Low.Derive .recursion [(free (.var u)).expand V.expansion]
      ((binaryCA p).expand V.expansion) := by
  rw [expand_binaryCA]
  exact free_rule_low k ctx (Low.bare_binary ctx u (hp.expand _))

theorem induction_low :
    Low.Derive .recursion [(free (.var u)).expand V.expansion]
      ((inductionScheme p).expand V.expansion) := by
  rw [expand_induction]
  exact free_rule_low k ctx (Low.bare_free_induction ctx u (hp.expand _))

omit k hp in
theorem choice_low (L : Expansion) {r : Form (N::N::Γ)} (q : QF r) :
    Low.Derive .recursion [] ((choice N r).expand L) := by
  rw [expand_choice]
  exact Low.bare_scalar_choice ctx (q.expand _)

omit k hp in
theorem sigma_low (L : Expansion) {r : Form (N::N::Γ)} (q : QF r) :
    Low.Derive .recursion [] ((inductionScheme (.ex N r)).expand L) := by
  rw [expand_induction,Form.expand]
  exact Low.bare_sigma_induction ctx (q.expand _)

end Idempotent_Ultrafilters.Higher.PRCode.Vocabulary
