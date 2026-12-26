module

public import Idempotent_Ultrafilters.MassReadout

/-! # Finite tests represented on the approximants of a stream -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.Space

open ForcingName

variable {M : Set V} {d : Space M} {P Q : ℕ → V → Prop}

/-- A finite test, with its action on generic filters left implicit. -/
def Readable (d : Space M) (P : ℕ → V → Prop) := ∃ T, d.Reads P T

namespace Readable

theorem congr (p : d.Readable P) (e : ∀ i x, x ∈ d.X → (P i x ↔ Q i x)) :
    d.Readable Q := by
  obtain ⟨T,ht⟩ := p
  exact ⟨T,ht.congr e (fun _ _ => Iff.rfl)⟩

theorem iff (p : d.Readable P) (q : d.Readable Q) :
    d.Readable (fun i x => P i x ↔ Q i x) :=
  ⟨_,p.choose_spec.iff q.choose_spec⟩

theorem neg (p : d.Readable P) : d.Readable (fun i x => ¬ P i x) :=
  ⟨_,p.choose_spec.neg⟩

theorem atom {A : V} (ha : A ∈ d.C) : d.Readable (fun _ x => x ∈ A) := by
  have ev : d.Event (constant A) :=
    ⟨constant_mem d.model (d.model.transitive d.alg.family ha),
      constant_stream d.model d.alg d.charge ha⟩
  exact ⟨_,(Reads.atom ev).congr (fun _ _ _ => by rw [readAt_constant])
    (fun _ _ => Iff.rfl)⟩

theorem pure (d : Space M) (A : Prop) : d.Readable (fun _ _ => A) := by
  have top : d.Readable (fun _ x => x ∈ d.X) := atom d.alg.univ
  by_cases e : A
  · exact top.congr fun _ _ hx => iff_of_true hx e
  · exact top.neg.congr fun _ _ hx => iff_of_false (not_not.mpr hx) e

variable {ι : Type*} [Finite ι] {R : ι → ℕ → V → Prop}

theorem all (r : ∀ b, d.Readable (R b)) :
    d.Readable (fun i x => ∀ b, R b i x) := by
  let _ := Fintype.ofFinite ι
  choose T ht using r
  refine ⟨_,(Reads.finite (R := R) (T := T) Finset.univ (fun b _ => ht b)).congr
    (fun _ _ _ => by simp) (fun _ _ => Iff.rfl)⟩

theorem some (r : ∀ b, d.Readable (R b)) :
    d.Readable (fun i x => ∃ b, R b i x) :=
  (all (R := fun b i x => ¬ R b i x) (fun b => (r b).neg)).neg.congr (fun _ _ _ => by simp)

end Readable

end Idempotent_Ultrafilters.Universe.Mass.Space
