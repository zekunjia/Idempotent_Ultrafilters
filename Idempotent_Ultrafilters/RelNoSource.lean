module

public import Idempotent_Ultrafilters.RelTranslate
public import Idempotent_Ultrafilters.RelUnique

/-! # Reduction to a principal summand by uniqueness of selective limits -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Rel

open Set

variable {p r u v q : Mixed.Family} {f g : ℕ → Mixed.Family}

theorem no_free_source_dc (h : TransitiveZF M) (hc : DependentChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hq : Mixed.FreeOn (reals M) q)
    (wq : family q ∈ M) (hi : Mixed.IdempotentOn (reals M) q)
    (hr : IsUF M r) (hf : Seq M f) (uf : ∀ i, IsUF M (f i)) (lf : Limits M p r f)
    (hne : ∀ i, ¬ ∃ w, Generated M p w ∧ product (reals M) w q = f i)
    (hg : Generated M p u) :
    product (reals M) u q = r → ¬ Mixed.FreeOn (reals M) u := by
  have ip := of_free wp hp.1
  have iq := of_free wq hq
  induction hg with
  | principal n => exact fun _ e => e.free n (point_self h n)
  | @limit v g hv gs he gen ih =>
    intro ev fv
    let T := fun i => product (reals M) (g i) q
    have ts : Seq M T := gs.product_right h iq
    by_cases e : {i | T i = r} ∈ p
    · obtain ⟨i,ei⟩ := ip.nonempty e
      obtain ⟨n,hn⟩ := ((gen i).uf h).of_not_free (ih i ei)
      have en : product (reals M) (point M n) q = r := hn ▸ (show product (reals M) (g i) q = r from ei)
      apply fv.free n
      have a := Two.finite_real h (finite_singleton n)
      apply (he _ a).mpr
      apply ip.upward e (gs.test_mem h a)
      intro j ej
      obtain ⟨m,hm⟩ := ((gen j).uf h).of_not_free (ih j ej)
      have em : product (reals M) (point M m) q = r :=
        hm ▸ (show product (reals M) (g j) q = r from ej)
      change {n} ∈ g j
      rw [hm,point_inj h hq hi (em.trans en.symm)]
      exact point_self h n
    · have lt : Limits M p r T := ev ▸ he.product_right h iq
      have nf : {i | f i ≠ r} ∈ p :=
        ip.upward ip.univ (hf.ne_const h hr)
          fun i _ eq => hne i ⟨v,.limit hv gs he gen,ev.trans eq.symm⟩
      have nt : {i | T i ≠ r} ∈ p :=
        (ip.compl_iff (ts.eq_mem h (Seq.const h hr.internal))).mpr e
      obtain ⟨i,ei⟩ := ip.nonempty (Limits.unique_dc h hc hp wp hr ts hf
        (fun j => ((gen j).uf h).product_right h iq) uf lt lf nt nf)
      exact hne i ⟨g i,gen i,ei⟩

theorem no_free_source (h : TransitiveZF M) (hc : InternalChoice M)
    (hp : SelectiveOn M p) (wp : family p ∈ M) (hq : Mixed.FreeOn (reals M) q)
    (wq : family q ∈ M) (hi : Mixed.IdempotentOn (reals M) q)
    (hr : IsUF M r) (hf : Seq M f) (uf : ∀ i, IsUF M (f i)) (lf : Limits M p r f)
    (hne : ∀ i, ¬ ∃ w, Generated M p w ∧ product (reals M) w q = f i)
    (hg : Generated M p u) :
    product (reals M) u q = r → ¬ Mixed.FreeOn (reals M) u :=
  no_free_source_dc h (hc.dependentChoice h) hp wp hq wq hi hr hf uf lf hne hg

end Rel


end Idempotent_Ultrafilters.Universe
