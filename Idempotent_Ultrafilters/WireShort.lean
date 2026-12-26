module

public import Idempotent_Ultrafilters.WireBlocks
public import Idempotent_Ultrafilters.WireLift
public import Idempotent_Ultrafilters.RawQuotientHit

/-! # Certificates of success for a bounded number of transitions -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

variable {M N : Set V}

namespace Wire

variable {P : Type} [Preorder P] {X : V} {S : Site M P}

open Collapse Machine

variable {D : V} {n : ℕ} {f : ℕ → V}

noncomputable abbrev raw {X : V} (b : Collapse.P {X}) := (Collapse.decode {X} b).val

def Short (X c : V) (n : ℕ) :=
  ∀ i : ℕ, ∀ y ∈ X, atIndex X c i y → i < n

theorem short_def (h : TransitiveZF M) (hx : X ∈ M) {k : ℕ}
    {c : Env k → V} {a : Env k → ℕ} (hc : Term M c) (ha : Number M a) :
    Definable M (fun v => Short X (c v) (a v)) := by
  unfold Short
  apply allNat h
  apply Tower.ball h (Term.param hx)
  have i := ((first M k).num h).lift
  exact (atIndex_def h hx hc.weaken.weaken i (first M _)).imp
    ((i.mem ha.lift.lift).congr fun _ _ => nat_mem)

theorem short_block (hf : ∀ i, f i ∈ X) (n : ℕ) :
    Short X (raw (block X f hf n)) n := fun i y _ e => ((mem_block hf n i y).mp e).1

theorem short_le {c : Collapse.P {X}} (hf : ∀ i, f i ∈ X)
    (hc : Short X (raw c) n) (e : c ≤ block X f hf n) : block X f hf n ≤ c := by
  intro z hz
  obtain ⟨i,y,hY,rfl⟩ := single_row (p := c) hz
  have hi := hc i y hY hz
  exact (mem_block hf n i y).mpr ⟨hi,
    (Collapse.decode {X} c).graph hz ((le_block hf n).mp e i hi)⟩

def Hit (R : V) (D c : V) := ∃ d ∈ R, d ∈ D ∧ d ⊆ c

theorem hit_def (h : TransitiveZF M) {R : V} (hr : R ∈ M) (hd : D ∈ M)
    {k : ℕ} {c : Env k → V} (hc : Term M c) :
    Definable M (fun v => Hit R D (c v)) := by
  unfold Hit
  apply Tower.bex h (Term.param hr)
  apply ((first M k).mem (Term.param hd)).and
  exact Tower.ball h (first M k) (fun v z => z ∈ c (drop v))
    ((first M (k+1)).mem hc.weaken.weaken)

theorem hit_iff (h : TransitiveZF M) (hk : ({X} : V) ∈ M) (c : Collapse.P {X}) :
    Hit (Collapse.site h hk).carrier D (raw c) ↔
      ∃ d : Collapse.P {X}, raw d ∈ D ∧ c ≤ d := by
  constructor
  · rintro ⟨d,hd,e,f⟩
    obtain ⟨p,rfl⟩ := ((Collapse.site h hk).elements d).mp hd
    exact ⟨p,e,f⟩
  · exact fun ⟨p,he,hp⟩ => ⟨_,(Collapse.site h hk).point p,he,hp⟩

end Wire

end Idempotent_Ultrafilters.Universe
