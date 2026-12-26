module

public import Idempotent_Ultrafilters.RelSignedBound
public import Idempotent_Ultrafilters.TransferExtraWeave

/-! # Recovering an entire sample from a spare agreement column -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Rel.Profile.Tag

open ForcingName Set

open Words Law MeasureTheory Filter
open scoped Classical
variable {M : Set V} {A R Y : Set ℕ} {s t : Sample} (f : ℕ → ℕ)

def raw := Dyadic.sampleCode (Dyadic.weave numbers)

theorem raw_onto (A : Set ℕ) : ∃ z, raw z = A := by
  obtain ⟨z,e⟩ := (Dyadic.sampleHomeo (Dyadic.weave numbers)).surjective
    (fun i => Decidable.decide (i ∈ A))
  refine ⟨z,?_⟩
  ext i
  change (Dyadic.sampleHomeo (Dyadic.weave numbers) z i = true) ↔ _
  rw [e,decide_eq_true_eq]

theorem even_bit (s : Sample) (n : ℕ) :
    n+n ∈ raw s ↔ Words.decode (n+1) ∈ support s.1 := by
  rw [raw,Dyadic.sampleCode_weave,SeedCode.zip_even]
  rfl

theorem odd_bit (s : Sample) (n : ℕ) : n+n+1 ∈ raw s ↔ s.2 n = true := by
  rw [raw,Dyadic.sampleCode_weave,SeedCode.zip_odd]
  rfl

def reading : Tests := fun i z m => z.2 (f (Bases.cell i m))

noncomputable def tagged : Tests := fun i z m =>
  if m = 0 then if i ∈ raw z then z.2 i else !(z.2 i) else reading f i z m

def header (R : Set ℕ) : Set ℕ := {i | Bases.cell i 0 ∈ R}

@[simp] theorem read_header (s : Sample) :
    header (agreement (tagged f) s) = raw s := by
  ext i
  change Bases.cell i 0 ∈ agreement _ s ↔ _
  by_cases e : i ∈ raw s <;> simp [tagged,e]

theorem agrees {T U : Tests} (ht : ∀ i m, m ≠ 0 → T i s m = U i s m)
    (r : Realizes T s Y) : Realizes U s Y := by
  refine ⟨r.1, fun i => ?_⟩
  obtain ⟨n,hn⟩ := r.2 i
  exact ⟨n+1,fun m hm h => (ht i m (by omega)).symm.trans (hn m hm (by omega))⟩

theorem realizes_iff : Realizes (tagged f) s Y ↔ Realizes (reading f) s Y :=
  ⟨agrees fun _ _ e => ite_eq_right e,agrees fun _ _ e => (ite_eq_right e).symm⟩

end Idempotent_Ultrafilters.Universe.Rel.Profile.Tag
