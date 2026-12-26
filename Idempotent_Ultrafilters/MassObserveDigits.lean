module

public import Idempotent_Ultrafilters.MassObserveCopies
public import Idempotent_Ultrafilters.TransferExtraWeave

/-! # Recovery of every column from the coded profile -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System

open ForcingName Set

open MeasureTheory Filter
open scoped Classical Topology

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

open Words Law Law.Orbit

set_option synthInstance.maxSize 512
variable (d : System N W v R)

namespace ListAll

variable {d} (l : d.ListAll) (c : Word ≃ ℕ)

variable {c} {T : Tests} {X : Set ℕ} {z : Sample}

theorem copy_answer (a : d.Single l.pos c.toEmbedding T X z)
    {j i k} (e : l.Copy j i k) : z.2 j = true ↔ T i z k = true := by
  obtain ⟨⟨Y,_,inf,h⟩,_,_,hit,_⟩ := a
  obtain ⟨b,p⟩ := h j
  obtain ⟨n,hn,ny⟩ := Diagonal.high inf b
  rw [← p n ny hn,hit,hit,e n]

theorem column (h : TransitiveZF W) (inc : N ⊆ W)
    (a : d.Single l.pos c.toEmbedding T X z)
    (mz : Dyadic.sampleCode (Dyadic.weave c) z ∈ reals W) (k : ℕ) :
    {i | T i z k = true} ∈ reals W := by
  have eq : {i | T i z k = true} = {i | ∃ j ∈ {n | z.2 n = true}, l.Copy j i k} := by
    ext i
    constructor
    · intro t
      obtain ⟨j,e⟩ := l.copy_exists i k
      exact ⟨j,(l.copy_answer a e).mpr t,e⟩
    · rintro ⟨j,b,e⟩
      exact (l.copy_answer a e).mp b
  rw [eq]
  exact l.copy_trace h inc k (Dyadic.sample_parts h mz).2

end ListAll

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.System
