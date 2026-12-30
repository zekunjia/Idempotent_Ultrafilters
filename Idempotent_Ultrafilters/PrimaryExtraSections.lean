module

public import Idempotent_Ultrafilters.PrimaryExtraDirect

/-!
# Two sections for direct-query formulas

Both sections are implemented with a single parameter by storing their
tables in separate columns. This identifies the syntactic classes with
their finite-height counterparts.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Primary

open Formula
open Cantor (Family Arithmetic large)

def restricted (U : Ultrafilter ℕ) (P : Formula → Prop) : Set Family :=
  {D | ∃ (f : Formula) (B : ℕ → ℕ) (v : List ℕ),
       P f ∧ ∀ X, X ∈ D ↔ f.eval U (bits X) B v}

variable {U V : Ultrafilter ℕ} {D : Family}

private theorem sections {f : Formula} {B : ℕ → ℕ} {v : List ℕ}
    (hf : Signed f) (hd : ∀ X, X ∈ D ↔ f.eval U (bits X) B v) :
    ∃ L H : Family, Arithmetic L ∧ Arithmetic H ∧ (Positive f → L ⊆ H) ∧
      (∀ X ∉ U, X ∈ D ↔ X ∈ L) ∧ (∀ X ∈ U, X ∈ D ↔ X ∈ H) := by
  refine ⟨_,_,⟨_,(answer_plain false f).finite_layer U B v⟩,
    ⟨_,(answer_plain true f).finite_layer U B v⟩,?_,?_,?_⟩
  · exact fun h X => h.monotone U B v (bits X)
  · exact fun X hx => (hd X).trans
      (hf.specialize U X B v (b := false) (iff_of_false hx (by decide)))
  · exact fun X hx => (hd X).trans
      (hf.specialize U X B v (b := true) (iff_of_true hx rfl))

private theorem shared {L H : Family} (hl : Arithmetic L) (hh : Arithmetic H) :
    ∃ (f g : Formula) (B : ℕ → ℕ), f.NoOracle ∧ g.NoOracle ∧
      (∀ X, X ∈ L ↔ f.eval U (bits X) B []) ∧
      ∀ X, X ∈ H ↔ g.eval U (bits X) B [] := by
  obtain ⟨f,F,a,af⟩ := (arithmetic_iff_noOracle L).mp hl
  obtain ⟨g,G,b,bg⟩ := (arithmetic_iff_noOracle H).mp hh
  let B := fun i : ℕ => if i.unpair.1 = 0 then F i.unpair.2 else G i.unpair.2
  refine ⟨_,_,B,a.column_plain false,b.column_plain true,?_,?_⟩
  · intro X
    rw [a.eval_column]
    simpa [B] using af U X
  · intro X
    rw [b.eval_column]
    simpa [B] using bg U X

theorem signed_class (U : Ultrafilter ℕ) : restricted U Signed = Cantor.Narrow U := by
  ext D
  rw [Cantor.narrow_sections]
  constructor
  · rintro ⟨f,B,v,hf,hd⟩
    obtain ⟨L,H,hl,hh,_,off,on⟩ := sections hf hd
    refine ⟨L,H,hl,hh,?_⟩
    ext X
    by_cases h : X ∈ U
    · simp [large,h,on X h]
    · simp [large,h,off X h]
  · rintro ⟨L,H,hl,hh,rfl⟩
    obtain ⟨f,g,B,a,b,af,bg⟩ := shared (U := U) hl hh
    refine ⟨_,B,[],Signed.disj (.conj .atom (.plain b)) (.conj (.neg .atom) (.plain a)),?_⟩
    intro X
    rw [eval_disj,eval,eval,eval,eval_direct,← af,← bg]
    rfl

theorem positive_class (U : Ultrafilter ℕ) : restricted U Positive = Cantor.Positive U := by
  ext D
  rw [Cantor.positive_sections]
  constructor
  · rintro ⟨f,B,v,hf,hd⟩
    obtain ⟨L,H,hl,hh,sub,off,on⟩ := sections hf.signed hd
    refine ⟨L,H,hl,hh,sub hf,?_⟩
    ext X
    by_cases h : X ∈ U
    · rw [on X h]
      exact ⟨fun g => .inr ⟨h,g⟩,fun g => g.elim (fun a => sub hf a) And.right⟩
    · simp [large,h,off X h]
  · rintro ⟨L,H,hl,hh,_,rfl⟩
    obtain ⟨f,g,B,a,b,af,bg⟩ := shared (U := U) hl hh
    refine ⟨_,B,[],Positive.disj (.plain a) (.conj .atom (.plain b)),?_⟩
    intro X
    rw [eval_disj,eval,eval_direct,← af,← bg]
    rfl

theorem signed_sections : D ∈ restricted U Signed ↔
    ∃ L H : Family, Arithmetic L ∧ Arithmetic H ∧ D = (large U ∩ H) ∪ ((large U)ᶜ ∩ L) := by
  rw [signed_class,Cantor.narrow_sections]

theorem positive_sections : D ∈ restricted U Positive ↔
    ∃ L H : Family, Arithmetic L ∧ Arithmetic H ∧ L ⊆ H ∧ D = L ∪ (large U ∩ H) := by
  rw [positive_class,Cantor.positive_sections]

theorem signed_iff_eq (hf : Free V) : large V ∈ restricted U Signed ↔ V = U := by
  rw [signed_class,Cantor.narrow_iff_eq hf]

theorem positive_iff_eq (hf : Free V) : large V ∈ restricted U Positive ↔ V = U := by
  rw [positive_class,Cantor.positive_iff_eq hf]

theorem complement_separates (hf : Free U) :
    (large U)ᶜ ∈ restricted U Signed \ restricted U Positive := by
  rw [signed_class,positive_class]
  exact ⟨Cantor.compl_large_atom,Cantor.compl_not_positive hf⟩

theorem signed_idempotent (hf : Free U) :
    (∃ V : Ultrafilter ℕ, Free V ∧ Idempotent V ∧ large V ∈ restricted U Signed) ↔
      Idempotent U := by
  rw [signed_class,Cantor.narrow_idempotent hf]

theorem positive_idempotent (hf : Free U) :
    (∃ V : Ultrafilter ℕ, Free V ∧ Idempotent V ∧ large V ∈ restricted U Positive) ↔
      Idempotent U := by
  constructor
  · rintro ⟨V,hv,hi,hd⟩
    rwa [← (positive_iff_eq hv).mp hd]
  exact fun hi => ⟨U,hf,hi,(positive_iff_eq hf).mpr rfl⟩

theorem hierarchy (hf : Free U) :
    restricted U Positive ⊂ restricted U Signed ∧
      restricted U Signed ⊂ {D : Family | Definable U (· ∈ D)} := by
  have full : {D : Family | Definable U (· ∈ D)} = Cantor.Broad U :=
    Set.ext fun _ => primary_iff_red
  rw [full,signed_class,positive_class]
  exact Cantor.strict_hierarchy hf

/-- A specific separation with no number quantifiers: shift by one. -/
theorem successor_witness (hf : Free U) :
    let V := U.map Nat.succ
    Free V ∧ V ≠ U ∧ AtPrefix [] U (fun X => X ∈ V) ∧
      large V ∉ restricted U Signed := by
  obtain ⟨hV,red,ne,hn⟩ := Cantor.successor_image hf
  dsimp only
  rw [signed_class]
  obtain ⟨F,hF,e⟩ := red.uniform
  refine ⟨hV,ne,(atPrefix_iff ..).mpr ⟨fun v x => bits (F v (support x)),
    fun v => (hF v).continuous,?_⟩,hn⟩
  intro x
  simpa only [support_bits,pairedPrefix] using e (support x)

theorem strict_at_empty_prefix (hf : Free U) :
    ∃ V : Ultrafilter ℕ, Free V ∧ AtPrefix [] U (fun X => X ∈ V) ∧
      large V ∉ restricted U Signed := by
  obtain ⟨hv,_,red,hn⟩ := successor_witness hf
  exact ⟨U.map Nat.succ,hv,red,hn⟩

end Idempotent_Ultrafilters.Primary
