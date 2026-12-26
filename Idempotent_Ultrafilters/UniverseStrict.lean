module

public import Idempotent_Ultrafilters.UniverseGround

/-!
# Strict strength with the same free-ultrafilter predicate

The two existential sentences below use literally the same unary formula
for freeness. Forgetting idempotence is then a deduction in pure logic.
The reverse implication fails even with dependent choice, given a
countable transitive ground with an inaccessible cardinal.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Strict

open ForcingName ZFSyntax Fragment

private theorem subst_cancel {n m : ℕ} (φ : Formula n) (u : Fin n → Fin m)
    (v : Fin m → Fin n) (e : Function.LeftInverse v u) :
    subst (subst φ u) v = φ := by
  induction φ generalizing m with
  | eq | mem => simp only [subst,e _]
  | neg _ ih => rw [subst,subst,ih _ _ e]
  | and _ _ ih jh => rw [subst,subst,ih _ _ e,jh _ _ e]
  | ex _ ih =>
    rw [subst,subst,ih]
    intro i
    cases i using Fin.cases <;> simp [liftIndex,e _]

theorem forget (T : Theory) (p q : Formula 1) :
    Provable T (implies (p.and q).ex p.ex) := by
  open Deduction in
    have step : inst (subst p (liftIndex (Fin.succ : Fin 0 → Fin 1))) 0 = p := by
      apply subst_cancel
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    unfold Provable implies
    apply Deduction.neg (q := p.ex)
    · refine .obtain (p := p.and q) (.left (.hyp (.head _))) ?_
      rw [Deduction.wk,subst]
      apply Deduction.witness 0
      rw [step]
      exact .left (.hyp (.head _))
    · exact .right (.hyp (.head _))

noncomputable def free : Formula 1 := Classical.choose (Fragment.freeOn (Fragment.top 0))
noncomputable def idem : Formula 1 := Classical.choose (idemTest (Fragment.top 0))
noncomputable def nuf := free.ex
noncomputable def iuf := (free.and idem).ex

variable {M : Set V}

theorem free_iff (h : TransitiveZF M) {x : V} (hx : x ∈ M) :
    free.sat M (Fin.cons x Fin.elim0) ↔
      ∃ W, family W = x ∧ Mixed.FreeOn (reals M) W := by
  exact (at_zf (Classical.choose_spec (Fragment.freeOn (Fragment.top 0))) h _
    (Definable.cons_mem hx (fun i => Fin.elim0 i))).symm

theorem idem_iff (h : TransitiveZF M) {W : Mixed.Family} (hw : family W ∈ M) :
    idem.sat M (Fin.cons (family W) Fin.elim0) ↔ Mixed.IdempotentOn (reals M) W := by
  exact (at_zf (Classical.choose_spec (idemTest (Fragment.top 0))) h _
    (Definable.cons_mem hw (fun i => Fin.elim0 i))).symm.trans idemTest_family

theorem nuf_iff (h : TransitiveZF M) : nuf.sat M Fin.elim0 ↔ HasFree M := by
  constructor
  · rintro ⟨x,mx,a⟩
    obtain ⟨W,rfl,w⟩ := (free_iff h mx).mp a
    exact ⟨W,mx,w⟩
  · rintro ⟨W,m,w⟩
    exact ⟨_,m,(free_iff h m).mpr ⟨W,rfl,w⟩⟩

theorem iuf_iff (h : TransitiveZF M) : iuf.sat M Fin.elim0 ↔ HasIdempotent M := by
  constructor
  · rintro ⟨x,mx,a,b⟩
    obtain ⟨W,rfl,w⟩ := (free_iff h mx).mp a
    exact ⟨W,mx,w,(idem_iff h mx).mp b⟩
  · rintro ⟨W,m,w,i⟩
    exact ⟨_,m,(free_iff h m).mpr ⟨W,rfl,w⟩,(idem_iff h m).mpr i⟩

theorem forward (T : Theory) : Provable T (implies iuf nuf) := forget T free idem

theorem strictness {A B : Set V} {U : Mixed.Family} (p : SeparationPair A B U)
    (T : Theory) (t : T.Holds A) :
    Provable T (implies iuf nuf) ∧ ¬ Provable T (implies nuf iuf) := by
  refine ⟨forward T,not_provable_of_countermodel p.lower t fun d => ?_⟩
  have f := (nuf_iff p.lower).mpr ⟨U,p.contains,p.free⟩
  exact p.no_idempotent ((iuf_iff p.lower).mp ((sat_implies nuf iuf _).mp d f))

theorem strictness_of_ground (e : zfcInaccessible.HasCTM) :
    (Provable zf (implies iuf nuf) ∧ ¬ Provable zf (implies nuf iuf)) ∧
    (Provable zfdc (implies iuf nuf) ∧ ¬ Provable zfdc (implies nuf iuf)) := by
  obtain ⟨M,_,c,d,t⟩ := e
  obtain ⟨h,a,_,r⟩ := (zfcInaccessible_iff d).mp t
  obtain ⟨_,_,_,_,_,p,_⟩ := r.separation_pair h c a
  exact ⟨strictness p zf (zf_holds p.lower),strictness p zfdc (zfdc_holds p.lower p.dependent)⟩

end Idempotent_Ultrafilters.Universe.Strict
