module

public import Idempotent_Ultrafilters.UniversePatterns
public import Idempotent_Ultrafilters.CollapsePredicateSite

/-!
# A uniform formula for labelled paths

We use the uniform formula calculus with the last free argument assigned
to the proposed sequence graph. The formula itself uses only the membership
language. In particular, neither the model nor any parameters specific to
a model occur in its construction.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

namespace Collapse.Spec

variable {k : ℕ} {W L C bits x z : World → Env k → V}

theorem traceRecord (hw : UTerm W) (hl : UTerm L) (hc : UTerm C)
    (hb : UTerm bits) (hx : UTerm x) (hz : UTerm z) :
    Defn fun w v => TraceRecord (W w v) (L w v) (C w v) (bits w v) (x w v) (z w v) := by
  unfold TraceRecord
  apply (functional hz).and
  apply Defn.and
  · apply ball hz
    apply bex omega
    apply bex hw.weaken.weaken
    exact ((top (k+1)).weaken.pair (top (k+2))).eq (top k).weaken.weaken
  apply ball omega
  apply bex hw.weaken
  have n := (top k).weaken
  have u := top (k+1)
  apply (hz.weaken.weaken.relation n u).and
  apply Defn.and
  · apply ball omega
    have i := top (k+2)
    exact (hc.weaken.weaken.weaken.relation u.weaken i).imp
      ((i.mem hx.weaken.weaken.weaken).iff (hb.weaken.weaken.weaken.relation u.weaken i))
  · apply ball hw.weaken.weaken
    have a := top (k+2)
    exact (hz.weaken.weaken.weaken.relation n.weaken.succ a).imp
      (hl.weaken.weaken.weaken.relation u.weaken a)

end Collapse.Spec

/-- The six arguments are the vertices, edges, mask, bits, real and
proposed graph, in that order. -/
noncomputable def traceEnv (W L C bits : V) (X : Set ℕ) (z : V) : Env 6 :=
  Fin.append (Fin.cons W (Fin.cons L (Fin.cons C (Fin.cons bits (fun _ : Fin 1 => real X)))))
    (fun _ : Fin 1 => z)

theorem trace_formula :
    ∃ φ : Formula 6, ∀ {M : Set V} {W L C bits : V} {X : Set ℕ} {z : V},
      TransitiveZF M → W ∈ M → L ∈ M → C ∈ M → bits ∈ M → X ∈ reals M → z ∈ M →
      (φ.sat M (traceEnv W L C bits X z) ↔ ∃ g, z = omegaGraph g ∧ Traces W L C bits X g) := by
  open Collapse.Spec in
    obtain ⟨φ,hφ⟩ := traceRecord (UTerm.var (0 : Fin 5)) (UTerm.var 1) (UTerm.var 2)
      (UTerm.var 3) (UTerm.var 4) UTerm.index
  refine ⟨φ,?_⟩
  intro M W L C bits X z h hw hl hc hb hx hz
  let v : Env 5 := Fin.cons W (Fin.cons L (Fin.cons C (Fin.cons bits (fun _ : Fin 1 => real X))))
  have hv : ∀ i, v i ∈ M := Definable.cons_mem hw (Definable.cons_mem hl
    (Definable.cons_mem hc (Definable.cons_mem hb (fun _ => hx))))
  exact (hφ ⟨M,h,z,hz⟩ v hv).symm.trans traceRecord_iff

end Idempotent_Ultrafilters.Universe
