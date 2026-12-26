module

public import Idempotent_Ultrafilters.MassHull

/-! # Definability of upper bounds and least upper bounds of events -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} (d : Space M) {k : ℕ} {a s t : Env k → V} {A : V}

theorem event_def (ht : Term M t) : Definable M fun v => d.Event (t v) :=
  (stream_def d.model d.alg.family d.charge.coded ht).congr fun v hv =>
    (and_iff_right (ht.closed v hv)).symm

/-- The site's raw comparison is defined on arbitrary codes. Its agreement
with inclusion modulo null error is only used for pairs of events. -/
def UpperCode (A t : V) : Prop := ∀ s ∈ A, d.site.refines s t

theorem upper_code_def (ha : Term M a) (ht : Term M t) :
    Definable M fun v => d.UpperCode (a v) (t v) := by
  unfold UpperCode
  apply Tower.ball d.model ha
  exact d.site.test (first M k) ht.weaken

theorem upper_code_iff {t : V} (ok : ∀ x ∈ A, d.Event x) (et : d.Event t) :
    d.UpperCode A t ↔ d.Upper A t :=
  forall_congr' fun x => forall_congr' fun hx =>
    (below_iff d.model d.alg d.charge (ok x hx).2 et.2).symm

theorem upper_def (ha : Term M a) (ht : Term M t)
    (ok : ∀ v, (∀ i, v i ∈ M) → ∀ x ∈ a v, d.Event x) :
    Definable M fun v => d.Event (t v) ∧ d.Upper (a v) (t v) :=
  ((d.event_def ht).and (d.upper_code_def ha ht)).congr fun v hv =>
    and_congr_right fun et => d.upper_code_iff (ok v hv) et

/-- A single formula works with arbitrary family parameters. It describes
the hull exactly when the family consists of events. -/
def HullCode (A s : V) : Prop :=
  d.Event s ∧ ∀ t ∈ M, d.Event t → d.UpperCode A t → d.site.refines s t

theorem hull_code_def (ha : Term M a) (hs : Term M s) :
    Definable M fun v => d.HullCode (a v) (s v) := by
  have t := first M k
  have test := (d.event_def t).imp
    ((d.upper_code_def ha.weaken t).imp (d.site.test hs.weaken t))
  apply (d.event_def hs).and
  exact test.all.congr fun _ _ => by simp only [drop_cons,Fin.cons_zero]

theorem hull_code_iff (ok : ∀ t ∈ A, d.Event t) (s : V) :
    d.HullCode A s ↔ d.Event s ∧ ∀ t, d.Event t → d.Upper A t → Below d.w s t := by
  refine and_congr_right fun es => ⟨?_,?_⟩
  · intro e t et ut
    exact (below_iff d.model d.alg d.charge es.2 et.2).mpr
      (e t et.1 et ((d.upper_code_iff ok et).mpr ut))
  · intro e t _ et ut
    exact (below_iff d.model d.alg d.charge es.2 et.2).mp
      (e t et ((d.upper_code_iff ok et).mp ut))

theorem least_def (ha : Term M a) (hs : Term M s)
    (ok : ∀ v, (∀ i, v i ∈ M) → ∀ x ∈ a v, d.Event x) :
    Definable M fun v => d.Least (a v) (s v) := by
  apply ((d.hull_code_def ha hs).and (d.upper_code_def ha hs)).congr
  intro v hv
  rw [d.hull_code_iff (ok v hv)]
  exact ⟨fun e => ⟨e.1.1,(d.upper_code_iff (ok v hv) e.1.1).mp e.2,e.1.2⟩,
    fun e => ⟨⟨e.1,e.2.2⟩,(d.upper_code_iff (ok v hv) e.1).mpr e.2.1⟩⟩

theorem upperHull (ma : A ∈ M) (ok : ∀ s ∈ A, d.Event s) :
    ∃ U ∈ M, d.UpperHull A U := by
  obtain ⟨E,me,ee⟩ := streams d.model d.alg.family d.charge.coded
  obtain ⟨U,mu,eu⟩ :=
    (d.hull_code_def (Term.param ma) (first M 0)).separate d.model me
  refine ⟨U,mu,fun s => ?_⟩
  rw [eu,d.hull_code_iff ok]
  exact ⟨And.right,fun e => ⟨(ee _).mpr e.1,e⟩⟩

end Idempotent_Ultrafilters.Universe.Mass.Space
