module

public import Idempotent_Ultrafilters.MassStream
public import Idempotent_Ultrafilters.UniverseTrackLift

/-! # The set of internally coded stable streams -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass

open ForcingName

variable {M : Set V} {C : V} {w : V → ℝ} {l : ℕ} {s : Env l → V}

def UniformWeight (M : Set V) (μ : Env l → V → ℝ) :=
  ∀ {k} (σ : Fin l → Fin k) {a : Env k → V}, Term M a →
    Cut M fun v => μ (v ∘ σ) (a v)

theorem stable_uniform (h : TransitiveZF M) {μ : Env l → V → ℝ}
    (hw : UniformWeight M μ) (hs : Term M s) :
    Definable M fun v => Stable (μ v) (s v) := by
  unfold Stable
  apply allNat h
  apply exNat h
  apply allNat h
  have n := (first M (l+1)).num h
  have i := (first M (l+2)).num h
  apply (Diagonal.le n.lift i).imp
  apply allNat h
  have j := (first M (l+3)).num h
  apply (Diagonal.le n.lift.lift j).imp
  have t := hs.weaken.weaken.weaken.weaken
  have d := (t.readAt i.lift h).symmetric (t.readAt j h) h
  have k := ((first M l).num h).lift.lift.lift
  exact (hw (fun x => x.succ.succ.succ.succ) d).lt (Cut.fraction h (Term.param (nat_mem_model h 1)) k) h

theorem stable_def (h : TransitiveZF M) (hw : Internal M w) (hs : Term M s) :
    Definable M fun v => Stable w (s v) :=
  stable_uniform (μ := fun _ => w) h (fun {_} _ {_} a => hw a) hs

theorem stream_uniform (h : TransitiveZF M) {c : Env l → V} {μ : Env l → V → ℝ}
    (hc : Term M c) (hw : UniformWeight M μ) (hs : Term M s) :
    Definable M fun v => Stream (c v) (μ v) (s v) := by
  unfold Stream
  apply (hs.eq (hs.trackGraph h (F := id) (fun t => t))).and
  apply Definable.and _ (stable_uniform h hw hs)
  apply allNat h
  exact (hs.weaken.readAt ((first M l).num h) h).mem hc.weaken

theorem stream_def (h : TransitiveZF M) (hc : C ∈ M) (hw : Internal M w) (hs : Term M s) :
    Definable M fun v => Stream C w (s v) :=
  stream_uniform (μ := fun _ => w) h (Term.param hc) (fun {_} _ {_} a => hw a) hs

/-- Bounding the graphs by the internal power set of a common product
ensures that the resulting family is a set in the model. -/
theorem streams (h : TransitiveZF M) (hc : C ∈ M) (hw : Internal M w) :
    ∃ S ∈ M, ∀ s, s ∈ S ↔ s ∈ M ∧ Stream C w s := by
  obtain ⟨P,mp,ep⟩ := Fusion.bound h h.infinity hc
  obtain ⟨Q,mq,eq⟩ := h.power _ mp
  obtain ⟨S,ms,es⟩ := (stream_def h hc hw (first M 0)).separate h mq
  refine ⟨S,ms,fun s => ?_⟩
  rw [es,eq]
  refine ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,?_⟩,e.2⟩⟩
  intro z hz
  rw [e.2.1] at hz
  obtain ⟨i,rfl⟩ := mem_omegaGraph.mp hz
  exact ep _ (nat_mem_omega i) _ (e.2.2.1 i)

end Idempotent_Ultrafilters.Universe.Mass
