module

public import Idempotent_Ultrafilters.LawLiteralCharge
public import Idempotent_Ultrafilters.LawLiteralDirect

/-! # Coherence of gate observations under every ground translation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge

open ForcingName Set MeasureTheory Filter Words Law.Orbit Collapse RelativeL
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ}

set_option synthInstance.maxSize 512

private def slotKey {p : Program N} {i : ℕ} : Slot p i → Option (Layout N × ℕ)
  | .native => none
  | .literal l j _ _ _ => some (l,j)

private theorem slotKey_injective {p : Program N} {i : ℕ} :
    Function.Injective (slotKey (p := p) (i := i)) := by
  intro x y
  cases x <;> cases y <;> simp [slotKey]

theorem countable_positions (hm : N.Countable) : Countable (Position N) := by
  let t : Program N → N := fun p => ⟨p.raw,p.inside⟩
  let : Countable N := hm.to_subtype
  let : Countable (Program N) := Function.Injective.countable
    (show Function.Injective t from fun _ _ e => Program.raw_inj (congrArg Subtype.val e))
  let u (l : Layout N) := (l.shape,l.tests,l.directory)
  let : Countable (Layout N) := Function.Injective.countable
    (show Function.Injective u by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩
      simp [u])
  let j (p : Position N) := (p.program,p.gate,slotKey p.slot)
  apply Function.Injective.countable (f := j)
  rintro ⟨p,k,h,s⟩ ⟨q,l,i,v⟩ e
  simp only [j,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl,eq⟩
  rw [slotKey_injective eq]

variable (d : System N W v R)

theorem same_term (hm : N.Countable) (hv : univ ∈ v) (g : Member (masks N))
    (p q : Position N) (e : p.term = q.term) :
    ∀ᵐ b ∂d.table.toMeasure, bit d (.inr (g,p)) b = bit d (.inr (g,q)) b := by
  let := countable_positions hm
  let : Nonempty (Position N) := ⟨p⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Position N)
  let idx (i n : ℕ) := ((f i).child n).map (Function.surjInv hf)
  have next (i n : ℕ) : (idx i n).map f = (f i).child n := by
    unfold idx
    cases (f i).child n <;> simp [Function.surjInv_eq hf]
  obtain ⟨C,s,_⟩ := Position.listing next
  have a := d.coherent_answers hm hv (s.interprets d)
  have c := ae_of_ae_map (sample_measurable _ _).aemeasurable a
  obtain ⟨i,rfl⟩ := hf p
  obtain ⟨j,rfl⟩ := hf q
  have agree : ∀ᵐ y ∂d.law.toMeasure,
      y (.inr (Position.label d (f i),none)) = y (.inr (Position.label d (f j),none)) := by
    filter_upwards [c] with y h
    exact h i j ((s.eq i).trans (e.trans (s.eq j).symm))
  have same := d.reads.same d.model d.universe_mem d.labels_mem d.sub d.valid g (origin d.model)
  rw [show d.law = d.table.map (side g) from same.symm] at agree
  exact ae_of_ae_map (side_measurable g).aemeasurable agree

theorem coherent (hm : N.Countable) (hv : univ ∈ v) :
    ∀ᵐ b ∂d.table.toMeasure, ∀ (g : Member (masks N)) (p q : Position N),
      p.term = q.term → bit d (.inr (g,p)) b = bit d (.inr (g,q)) b := by
  let := countable_positions hm
  let := countable_member d.model hm (masks_mem d.model)
  exact ae_all_iff.mpr fun g => ae_all_iff.mpr fun p => ae_all_iff.mpr fun q =>
    ae_all_iff.mpr fun e => same_term d hm hv g p q e

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.LiteralCharge
