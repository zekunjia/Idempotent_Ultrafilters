module

public import Idempotent_Ultrafilters.FefermanModel
public import Idempotent_Ultrafilters.UniverseLeast
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.RawPath
public import Idempotent_Ultrafilters.CollapseStages

/-!
# Finite supports under changes of presentation

A presentation is another generic with the same full extension and the
same finite-stage real domain. A name with support a has the same value
in any two presentations that agree on those rows.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Feferman

open ForcingName Collapse

variable {M : Set V} {G H J : Set (P rows)} {a b c u x : V}

def block (a : V) := FiniteV a ∧ a ⊆ rows

theorem block.join (ha : block a) (hb : block b) : block (a ∪ b) :=
  ⟨ha.1.union hb.1,fun _ h => (ZFSet.mem_union.mp h).elim (fun e => ha.2 e) (fun e => hb.2 e)⟩

theorem left_le (a b : V) : a ⊆ a ∪ b := fun _ hz => ZFSet.mem_union.mpr (.inl hz)
theorem right_le (a b : V) : b ⊆ a ∪ b := fun _ hz => ZFSet.mem_union.mpr (.inr hz)

theorem trace_down (e : a ⊆ b) (eq : trace b H = trace b J) : trace a H = trace a J := by
  rw [← trace_trace e H,← trace_trace e J,eq]

/-- All presentations of the same pointed pair (full universe, seed). -/
structure View (h : TransitiveZF M) (G H : Set (P rows)) : Prop where
  generic : (cohen h).GroundGeneric H
  outer : (cohen h).ext H = (cohen h).ext G
  domain : seed h H = seed h G

variable {h : TransitiveZF M}

theorem View.same (v : View h G H) : model h H = model h G := by
  rw [model,model,v.outer,v.domain]

theorem View.start (hg : (cohen h).GroundGeneric G) : View h G G := ⟨hg,rfl,rfl⟩

/-- Finite support relative to the pointed pair, not to the entire forcing. -/
def Fixed (h : TransitiveZF M) (G : Set (P rows)) (a u : V) :=
  ∀ ⦃H J⦄, View h G H → View h G J → trace a H = trace a J →
    (cohen h).value H u = (cohen h).value J u

theorem Fixed.mono (f : Fixed h G a u) (e : a ⊆ b) : Fixed h G b u :=
  fun _ _ v w eq => f v w (trace_down e eq)

/-- Retain a single finite condition for both atomic assertions. -/
theorem retain (v : View h G H) {X T w y : V} (mx : X ∈ M) (mt : T ∈ M)
    (mw : w ∈ M) (my : y ∈ M)
    (ha : (cohen h).value H y ∈ (cohen h).value H X)
    (hr : ZFSet.pair ((cohen h).value H w) ((cohen h).value H y) ∈ (cohen h).value H T) :
    ∃ p ∈ H, ∀ J, View h G J → p ∈ J →
      (cohen h).value J y ∈ (cohen h).value J X ∧
      ZFSet.pair ((cohen h).value J w) ((cohen h).value J y) ∈ (cohen h).value J T := by
  let S := cohen h
  have mp : S.orderedName w y ∈ M :=
    (S.orderedName_term h (Term.param (n := 0) mw) (Term.param my)).closed
      Fin.elim0 (fun i => Fin.elim0 i)
  have hv := v.generic
  have meets := S.meets h hv
  obtain ⟨p,hp,fac⟩ := (S.atomic_mem_truth hv.1 meets my mx).mp ha
  rw [← S.orderedName_value hv.1.inhabited] at hr
  obtain ⟨q,hq,rel⟩ := (S.atomic_mem_truth hv.1 meets mp mt).mp hr
  obtain ⟨r,hr',rp,rq⟩ := hv.1.common hp hq
  refine ⟨r,hr',fun J j hj => ?_⟩
  have hjg := j.generic
  have meet := S.meets h hjg
  rw [← S.orderedName_value hjg.1.inhabited]
  exact ⟨(S.atomic_mem_truth hjg.1 meet my mx).mpr ⟨_,hjg.1.upward hj rp,fac⟩,
    (S.atomic_mem_truth hjg.1 meet mp mt).mpr ⟨_,hjg.1.upward hj rq,rel⟩⟩

end Idempotent_Ultrafilters.Universe.Feferman
