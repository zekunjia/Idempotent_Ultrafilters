module

public import Idempotent_Ultrafilters.MassChargeCode
public import Idempotent_Ultrafilters.MassConsistent

/-!
# Compactness for ground-definable constraints on probability charges

Closedness only tests convergence at sets in the model. In particular,
a closed constraint cannot distinguish different extensions of the same
internal readings. Finite satisfiability need not supply a definable
selection of charges or a definable sequence of finite tests.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName Filter
open scoped Topology

/-- Stability of a constraint under pointwise limits, relative to the
charges on X. The index filter need not have an internal trace here. -/
structure Closed (M : Set V) (X : V) (P : (V → ℝ) → Prop) : Prop where
  limit : ∀ {u : Ultrafilter V} {v : V → V → ℝ} {w : V → ℝ},
    (∀ᶠ i in u, Charge M X (v i)) → Charge M X w →
    (∀ A ∈ M, Tendsto (fun i => v i A) u.toFilter (𝓝 (w A))) →
    (∀ᶠ i in u, P (v i)) → P w

variable {M : Set V} {A B X : V} {w : V → ℝ}

namespace Closed

variable {P Q : (V → ℝ) → Prop}

/-- The limit of a constant family may be represented by any charge
agreeing on the ground sets. -/
theorem transfer (hp : Closed M X P) {w' : V → ℝ}
    (hw : Charge M X w) (hw' : Charge M X w') (e : ∀ A ∈ M, w' A = w A) (p : P w) :
    P w' := by
  apply hp.limit (u := pure ∅) (v := fun _ => w)
    (Eventually.of_forall fun _ => hw) hw' _ (Eventually.of_forall fun _ => p)
  intro a ha
  rw [e a ha]
  exact tendsto_const_nhds

theorem eq (ha : A ∈ M) (hb : B ∈ M) : Closed M X (fun w => w A = w B) where
  limit _ _ t e := tendsto_nhds_unique_of_eventuallyEq (t A ha) (t B hb) e

theorem eq_const (ha : A ∈ M) (r : ℝ) : Closed M X (fun w => w A = r) where
  limit _ _ t e := tendsto_nhds_unique_of_eventuallyEq (t A ha) tendsto_const_nhds e

theorem le (ha : A ∈ M) (hb : B ∈ M) : Closed M X (fun w => w A ≤ w B) where
  limit _ _ t e := le_of_tendsto_of_tendsto (t A ha) (t B hb) e

theorem and (hp : Closed M X P) (hq : Closed M X Q) :
    Closed M X (fun w => P w ∧ Q w) where
  limit ev hw t e := ⟨hp.limit ev hw t (e.mono fun _ h => h.1),
    hq.limit ev hw t (e.mono fun _ h => h.2)⟩

theorem or (hp : Closed M X P) (hq : Closed M X Q) :
    Closed M X (fun w => P w ∨ Q w) where
  limit ev hw t e := (Ultrafilter.eventually_or.mp e).imp
    (hp.limit ev hw t) (hq.limit ev hw t)

theorem all {ι : Sort*} {R : ι → (V → ℝ) → Prop} (hr : ∀ i, Closed M X (R i)) :
    Closed M X (fun w => ∀ i, R i w) where
  limit ev hw t e i := (hr i).limit ev hw t (e.mono fun _ h => h i)

theorem ball {R : V → (V → ℝ) → Prop} (hr : ∀ a ∈ A, Closed M X (R a)) :
    Closed M X (fun w => ∀ a ∈ A, R a w) where
  limit ev hw t e a ha := (hr a ha).limit ev hw t (e.mono fun _ h => h a ha)

end Closed

theorem compact_net {P : V → (V → ℝ) → Prop}
    (h : TransitiveZF M) (hc : InternalChoice M) (ha : A ∈ M) (mx : X ∈ M)
    (transfer : ∀ a ∈ A, ∀ w v, Charge M X w → Charge M X v →
      (∀ B ∈ M, v B = w B) → P a w → P a v)
    (defn : ∀ {k} {a c : Env k → V}, Term M a → Term M c →
      Definable M fun v => P (a v) (tableWeight X (c v)))
    (sat : ∀ F, F ⊆ A → FiniteV F → ∃ w, Charge M X w ∧ ∀ a ∈ F, P a w) :
    ∃ (w : V → ℝ) (u : Ultrafilter V), Charge M X w ∧
      (∀ᶠ c in u, Charge M X (tableWeight X c)) ∧
      (∀ B ∈ M, Tendsto (fun c => tableWeight X c B) u.toFilter (𝓝 (w B))) ∧
      ∀ a ∈ A, ∀ᶠ c in u, P a (tableWeight X c) := by
  have tableSat (F : V) (sub : F ⊆ A) (fin : FiniteV F) :
      ∃ c ∈ tables M X, ∀ a ∈ F, P a (tableWeight X c) := by
    obtain ⟨v,hv,hp⟩ := sat F sub fin
    obtain ⟨c,mc,ec⟩ := hv.table h mx
    exact ⟨c,mc,fun a e =>
      transfer a (sub e) _ _ hv (mem_tables.mp mc).2.2 ec (hp a e)⟩
  obtain ⟨u,tr,inside,holds⟩ :=
    consistent h hc ha (tables_mem h mx) (P := fun a c => P a (tableWeight X c)) defn tableSat
  have ev : ∀ᶠ c in u, Charge M X (tableWeight X c) :=
    inside.mono fun _ mc => (mem_tables.mp mc).2.2
  have hw := Charge.limit h tr (tableWeight_family h mx) ev
  exact ⟨_,u,hw,ev,fun B mb => tendsto_ulim (ev.mono fun _ v => v.bounded B mb),holds⟩

/-- Every finite subfamily may be solved separately. A traced ultrafilter
on the single ground domain of charge tables yields one simultaneous
solution whose lower-cut comparisons remain definable in the model. -/
theorem compact {P : V → (V → ℝ) → Prop}
    (h : TransitiveZF M) (hc : InternalChoice M) (ha : A ∈ M) (mx : X ∈ M)
    (closed : ∀ a ∈ A, Closed M X (P a))
    (defn : ∀ {k} {a c : Env k → V}, Term M a → Term M c →
      Definable M fun v => P (a v) (tableWeight X (c v)))
    (sat : ∀ F, F ⊆ A → FiniteV F → ∃ w, Charge M X w ∧ ∀ a ∈ F, P a w) :
    ∃ w, Charge M X w ∧ ∀ a ∈ A, P a w := by
  obtain ⟨w,_,hw,ev,lim,ok⟩ := compact_net (P := P) h hc ha mx
    (fun a ha _ _ => (closed a ha).transfer) defn sat
  exact ⟨w,hw,fun a ma => (closed a ma).limit ev hw lim (ok a ma)⟩

end Idempotent_Ultrafilters.Universe.Mass
