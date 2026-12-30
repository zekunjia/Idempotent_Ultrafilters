module

public import Idempotent_Ultrafilters.LawProgramTerms
public import Idempotent_Ultrafilters.LawProgramLedger
public import Idempotent_Ultrafilters.LawProgramEnumeration
public import Idempotent_Ultrafilters.LawReindexTransfer

/-! # One list of the terms decoded from the entire ground library -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program

open ForcingName Set MeasureTheory Filter Words Law.Orbit
open scoped Classical

variable {N W : Set V} {v : Mixed.Family} {R : Set ℕ} (P : Program N) (d : System N W v R)

set_option synthInstance.maxSize 512

variable (f : ℕ → Program N) (k : ℕ → ℕ)
  (op : ∀ i, 3 ≤ opcode (f i).raw (k i))
  (onto : ∀ P : Program N, ∀ j, 3 ≤ opcode P.raw j → ∃ i, f i = P ∧ k i = j)

include onto in
theorem indexed :
    ∃ C : Listing, (∀ i, C.term i = (f i).tree (k i)) ∧
      ∀ i j, (f i).below (k i) j → ∃ b, C.index i j = some b ∧ f b = f i ∧ k b = j := by
  let t := fun i => (f i).tree (k i)
  have cl (i j : ℕ) (u : Law.Term) (eq : (t i).child j = some u) : ∃ b, t b = u := by
    rw [show t i = (f i).tree (k i) from rfl,tree_child] at eq
    split at eq
    · rename_i a
      obtain ⟨b,r,s⟩ := onto _ _ a.2
      exact ⟨b,by rw [show t b = (f b).tree (k b) from rfl,r,s]; exact Option.some.inj eq⟩
    contradiction
  obtain ⟨L,hL⟩ := Listing.of_closed cl
  have slot (i j) : ∃ o : Option ℕ, L.base.index (L.slot i) j = o.map L.slot ∧
      ((f i).below (k i) j → ∃ b, o = some b ∧ f b = f i ∧ k b = j) := by
    by_cases e : (f i).below (k i) j
    · obtain ⟨b,r,s⟩ := onto _ _ e.2
      have ch := L.base.child (L.slot i) j
      change (L.term i).child j = _ at ch
      rw [hL] at ch
      dsimp only [t] at ch
      rw [tree_child,ite_eq_left e] at ch
      refine ⟨some b,?_,fun _ => ⟨b,rfl,r,s⟩⟩
      cases ho : L.base.index (L.slot i) j with
      | none => rw [ho] at ch; contradiction
      | some n =>
        rw [ho,Option.map_some] at ch
        apply congrArg some
        apply L.base.inj
        change L.base.term n = L.term b
        rw [hL]
        dsimp only [t]
        rw [r,s]
        exact (Option.some.inj ch).symm
    exact ⟨L.index i j,L.child _ _,fun he => (e he).elim⟩
  choose idx hx hy using slot
  exact ⟨⟨L.base,L.slot,idx,hx⟩,fun i => congrFun hL i,hy⟩

include op onto in
theorem indexed_law :
    ∃ C : Listing, (∀ i, C.term i = (f i).tree (k i)) ∧
      (∀ i j, (f i).below (k i) j → ∃ b, C.index i j = some b ∧ f b = f i ∧ k b = j) ∧
      Interprets d.law numbers.toEmbedding (fun i => (f i).gateLabel d (k i)) C.tests := by
  obtain ⟨C,eq,b⟩ := indexed f k onto
  refine ⟨C,eq,b,ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ?_⟩
  filter_upwards [(f i).tree_equation d (op i) m] with y hy
  rw [Listing.tests,eq]
  apply hy
  · intro n
    simp only [sample,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
  intro j hj
  obtain ⟨a,u,x,z⟩ := b i j hj
  simp only [Listing.answers,u,Option.map_some,Option.getD_some,sample,x,z]

include op onto in
theorem listing :
    ∃ C : Listing, (∀ i, C.term i = (f i).tree (k i)) ∧
      Interprets d.law numbers.toEmbedding (fun i => (f i).gateLabel d (k i)) C.tests := by
  obtain ⟨C,eq,_,a⟩ := indexed_law d f k op onto
  exact ⟨C,eq,a⟩

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Program
