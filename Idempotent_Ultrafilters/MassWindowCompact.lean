module

public import Idempotent_Ultrafilters.MassWindowCode

/-! # Compactness with growing windows and a fixed marginal -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Set

variable {M N : Set V}

open Filter

variable {X C D : V} {w : V → ℝ} {R : V → ℕ → ℕ → V}
  {P : V → (V → ℝ) → Prop}

/-- A family of finite tests, with the second coordinate encoding
the requested precision. -/
def Check (C : V) (w : V → ℝ) (P : V → (V → ℝ) → Prop)
    (R : V → ℕ → ℕ → V) (a : V) (v : V → ℝ) :=
  (∀ A ∈ C, v A = w A) ∧ P (leftPart a) v ∧ Solves v (R (leftPart a)) (num (rightPart a))

theorem check_def (h : TransitiveZF M) (alg : Algebra M X C) (hw : Charge M X w)
    (rt : WindowTerm M R)
    (dp : ∀ {k} {a c : Env k → V}, Term M a → Term M c →
      Definable M fun v => P (a v) (tableWeight X (c v)))
    {k} {a c : Env k → V} (ta : Term M a) (tc : Term M c) :
    Definable M fun v => Check C w P R (a v) (tableWeight X (c v)) := by
  apply Definable.and _ ((dp (ta.leftPart h) tc).and
    (solves_def h alg.space rt tc (ta.leftPart h) ((ta.rightPart h).num h)))
  apply Tower.ball h (Term.param alg.family)
  exact (tableWeight_cut h (Term.param alg.space) tc.weaken (first M k)).eq
    (hw.coded (first M k)) h

theorem compact_windows (h : TransitiveZF M) (hc : InternalChoice M)
    (alg : Algebra M X C) (hw : Charge M X w) (md : D ∈ M) (ne : ∃ a, a ∈ D)
    (rt : WindowTerm M R)
    (win : ∀ a ∈ D, ∃ ι : Type 1, Finite ι ∧ Nonempty (Window M X C w (R a) ι))
    (closed : ∀ a ∈ D, Closed M X (P a))
    (dp : ∀ {k} {a c : Env k → V}, Term M a → Term M c →
      Definable M fun v => P (a v) (tableWeight X (c v)))
    (sat : ∀ F, F ⊆ ZFSet.prod D ZFSet.omega → FiniteV F →
      ∃ v, Charge M X v ∧ ∀ a ∈ F, Check C w P R a v) :
    ∃ v, Charge M X v ∧ (∀ A ∈ C, v A = w A) ∧ ∀ a ∈ D, P a v ∧ Exhausts v (R a) := by
  have mp := ((Term.param md).product (Term.param h.infinity) h).closed Fin.elim0
    (fun i => Fin.elim0 i)
  have transfer : ∀ a ∈ ZFSet.prod D ZFSet.omega, ∀ v z, Charge M X v → Charge M X z →
      (∀ B ∈ M, z B = v B) → Check C w P R a v → Check C w P R a z := by
    intro a ma v z hv hz eq
    obtain ⟨b,mb,k,_,rfl⟩ := ZFSet.mem_prod.mp ma
    simp only [Check,leftPart_pair,rightPart_pair]
    rintro ⟨agree,ok,n,hn⟩
    obtain ⟨_,_,⟨r⟩⟩ := win b mb
    refine ⟨fun A ha => (eq _ (h.transitive alg.family ha)).trans (agree A ha),
      (closed b mb).transfer hv hz eq ok,n,hn.mono fun i hi => ?_⟩
    rwa [eq _ (r.inside n i)]
  obtain ⟨z,u,hz,ev,cv,ok⟩ := compact_net (P := Check C w P R) h hc mp alg.space transfer
    (fun ta tc => check_def h alg hw rt dp ta tc) sat
  have test (a) (ma : a ∈ D) (k : ℕ) : ∀ᶠ c in u,
      (∀ A ∈ C, tableWeight X c A = w A) ∧ P a (tableWeight X c) ∧
        Solves (tableWeight X c) (R a) k := by
    have m := ZFSet.mem_prod.mpr ⟨a,ma,nat k,nat_mem_omega k,rfl⟩
    simpa only [Check,leftPart_pair,rightPart_pair,num_nat] using ok _ m
  obtain ⟨b,mb⟩ := ne
  have agree := (test b mb 0).mono fun c e => e.1
  refine ⟨z,hz,fun A ha => ?_,fun a ma => ⟨(closed a ma).limit ev hz cv
    ((test a ma 0).mono fun _ e => e.2.1),?_⟩⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (cv _ (h.transitive alg.family ha))
      tendsto_const_nhds (agree.mono fun c e => e A ha)
  · obtain ⟨ι,fi,⟨r⟩⟩ := win a ma
    apply r.limit h alg hw (ev.and agree) cv
    intro ε he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    exact (test a ma k).mono fun _ e => solves_bound hk e.2.2

end Idempotent_Ultrafilters.Universe.Mass
