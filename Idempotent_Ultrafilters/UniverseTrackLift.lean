module

public import Idempotent_Ultrafilters.UniverseTrack
public import Idempotent_Ultrafilters.UniverseProjectPair
public import Idempotent_Ultrafilters.RawPathCode

/-! # Projecting one coordinate of a paired track -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M : Set V} {k : ℕ} {z : Env k → V}

namespace Track

noncomputable def firsts (s : ℕ → V) (i : ℕ) := leftPart (s i)
noncomputable def seconds (s : ℕ → V) (i : ℕ) := rightPart (s i)

theorem firsts_mem (h : TransitiveZF M) {s : ℕ → V} (hs : omegaGraph s ∈ M) :
    omegaGraph (firsts s) ∈ M :=
  Site.map_omega h hs (F := leftPart) (fun t => t.leftPart h)

theorem seconds_mem (h : TransitiveZF M) {s : ℕ → V} (hs : omegaGraph s ∈ M) :
    omegaGraph (seconds s) ∈ M :=
  Site.map_omega h hs (F := rightPart) (fun t => t.rightPart h)

end Track

/-- A track may be accessed through a variable graph. This construction is
total even for a partial or malformed input graph. -/
theorem Term.trackGraph (hz : Term M z) (h : TransitiveZF M) {F : V → V} (hf : Endomap M F) :
    Term M fun v => omegaGraph (fun i => F (Universe.readAt (z v) i)) := by
  let s (v : Env k) (i : ℕ) := F (Universe.readAt (z v) i)
  have inside (v) (hv : ∀ i, v i ∈ M) : omegaGraph (s v) ∈ M := by
    have t := hf ((Term.param (hz.closed v hv)).readAt ((first M 0).num h) h)
    obtain ⟨Y,hy,ey⟩ := t.graph_mem h h.infinity
    have eq : Y = omegaGraph (s v) := by
      apply ZFSet.ext
      intro w
      rw [ey,mem_omegaGraph]
      constructor
      · rintro ⟨x,hx,e⟩
        obtain ⟨i,rfl⟩ := mem_omega.mp hx
        exact ⟨i,by simpa only [s,num_nat] using e⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,nat_mem_omega i,by simp only [num_nat,s]⟩
    rwa [← eq]
  apply Term.of_graph inside
  have range : Definable M (fun v : Env (k+2) =>
      ∃ i, ZFSet.pair (nat i) (s (drop (drop v)) i) = v 0) := by
    apply exNat h
    have i := (first M (k+2)).num h
    exact (i.pair (hf (hz.weaken.weaken.weaken.readAt i h)) h).eq (first M (k+1)).weaken
  apply (((first M (k+1)).mem (first M k).weaken).iff range).all.congr
  intro v hv
  simp only [Fin.cons_zero,drop_cons,← mem_omegaGraph]
  exact ⟨fun e => h.extensionality (hv 0) (inside (drop v) (fun _ => hv _)) e,
    fun e w _ => by rw [e]; rfl⟩

theorem Term.firstsGraph (hz : Term M z) (h : TransitiveZF M) :
    Term M fun v => omegaGraph (Track.firsts (Universe.readAt (z v))) :=
  hz.trackGraph h (F := Universe.leftPart) (fun t => t.leftPart h)

theorem Term.secondsGraph (hz : Term M z) (h : TransitiveZF M) :
    Term M fun v => omegaGraph (Track.seconds (Universe.readAt (z v))) :=
  hz.trackGraph h (F := Universe.rightPart) (fun t => t.rightPart h)

namespace Track

theorem project_internal (h : TransitiveZF M) {Q : Rule} (hq : Internal M Q) :
    Internal M (fun n X s => Q n X (firsts s)) := by
  intro l n X r hn hx hr
  apply (hq hn hx (hr.firstsGraph h)).congr
  intro v _
  rw [show readAt (omegaGraph (firsts (readAt (r v)))) = firsts (readAt (r v)) from
    funext (readAt_graph _)]

theorem project_local {Q : Rule} (hq : Local Q) :
    Local (fun n X s => Q n X (firsts s)) :=
  fun n X Y s t e d => hq n X Y (firsts s) (firsts t) e fun i hi => congrArg leftPart (d i hi)

end Track

end Idempotent_Ultrafilters.Universe
