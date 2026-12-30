module

public import Idempotent_Ultrafilters.JumpTranslationLists

/-! # Universal domains for effective finite oracle certificates

A uniform enumeration of finite certificates compiles by specialization.
The same compiler works for signed traces and for separate query lists.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.Jump.Domains

open Nat.Partrec Encodable Denumerable
open Truth (Rel)

abbrev Check := Rel → ℕ → Prop

def accepts (Q : Check) (B : Rel) (e x : ℕ) :=
  ∃ w n, n ∈ (ofNat Code e).eval (Nat.pair x w) ∧ Q B n

def signed : Check := fun B n => Matches B (ofNat Trace n)
def separate : Check := fun B n => Lists.agrees B (ofNat Lists.Block n)

theorem signed_iff (B : Rel) (e x : ℕ) :
    accepts signed B e x ↔ Halts B e x := by
  constructor
  · rintro ⟨w,n,a,b⟩
    exact ⟨w,ofNat Trace n,by rwa [encode_ofNat],b⟩
  · rintro ⟨w,l,a,b⟩
    exact ⟨w,encode l,a,by simpa only [signed,ofNat_encode]⟩

theorem separate_iff (B : Rel) (e x : ℕ) :
    accepts separate B e x ↔ Lists.stops B e x := (Lists.stops_iff B e x).symm

/-- Parameters are fixed in the program, never in the oracle. -/
theorem compile {F : ℕ →. ℕ} (h : Partrec F) :
    ∃ c : ℕ → ℕ, Primrec c ∧ ∀ Q B e x,
      accepts Q B (c e) x ↔ ∃ w n, n ∈ F (Nat.pair e (Nat.pair x w)) ∧ Q B n := by
  obtain ⟨p,rfl⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  exact ⟨fun e => encode (p.curry e),
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const p) Primrec.id),
    fun Q B e x => by simp only [accepts,ofNat_encode,Code.eval_curry]⟩

def simulate (z : ℕ) : Part ℕ :=
  (ofNat Code z.unpair.1.unpair.1).eval (Nat.pair z.unpair.1.unpair.2 z.unpair.2)

theorem simulate_rec : Partrec simulate := by
  have a := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  exact Code.eval_part.comp ((Primrec.ofNat Code).comp (Primrec.fst.comp a)).to_comp
    (Primrec₂.natPair.comp (Primrec.snd.comp a) (Primrec.snd.comp Primrec.unpair)).to_comp

theorem universal :
    ∃ u : ℕ, ∀ Q B e x, accepts Q B u (Nat.pair e x) ↔ accepts Q B e x := by
  obtain ⟨p,h⟩ := Code.exists_code.mp (Partrec.nat_iff.mp simulate_rec)
  exact ⟨encode p,fun Q B e x => by
    simp only [accepts,ofNat_encode,h,simulate,Nat.unpair_pair]⟩

theorem specialize :
    ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ ∀ Q B e a x,
      accepts Q B (s e a) x ↔ accepts Q B e (Nat.pair a x) := by
  let f (z : ℕ) :=
    (ofNat Code z.unpair.1.unpair.1).eval
      (Nat.pair (Nat.pair z.unpair.1.unpair.2 z.unpair.2.unpair.1) z.unpair.2.unpair.2)
  have l := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have r := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  have hf : Partrec f :=
    Code.eval_part.comp ((Primrec.ofNat Code).comp (Primrec.fst.comp l)).to_comp
      (Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.snd.comp l)
        (Primrec.fst.comp r)) (Primrec.snd.comp r)).to_comp
  obtain ⟨c,hc,eq⟩ := compile hf
  exact ⟨fun e a => c (Nat.pair e a),(hc.comp Primrec₂.natPair).to₂,
    fun Q B e a x => by rw [eq]; simp only [f,Nat.unpair_pair,accepts]⟩

end Idempotent_Ultrafilters.Higher.Internal.Jump.Domains
