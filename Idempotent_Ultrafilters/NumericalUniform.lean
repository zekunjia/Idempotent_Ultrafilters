module

public import Idempotent_Ultrafilters.SatUpdateOp
public import Idempotent_Ultrafilters.NumericalIndex
public import Idempotent_Ultrafilters.SatMixBase
public import Idempotent_Ultrafilters.NumericalTrace

/-! # Uniform primitive computations on nonstandard registers -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {C : Frame} {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal Encodable
open scoped Classical

abbrev RegisterMap := {indexed : Bool} → (D : Frame indexed) → D.Num → D.Num

/-- One primitive recursive expression, also on nonstandard inputs. -/
def Uniform (x : RegisterMap) : Prop :=
  ∃ p : Pure, ∀ {indexed : Bool} (D : Frame indexed) (n : D.Num), D.calc (fun _ => n) p = x D n

namespace Uniform

variable {x y z t : RegisterMap}

theorem input : Uniform fun _ n => n := ⟨.var 0,fun _ _ => rfl⟩

theorem num (i : ℕ) : Uniform fun D _ => D.numeral i :=
  ⟨.num i,fun D _ => D.calc_num _ i⟩

theorem unary (a : Uniform x) {f : ℕ → ℕ} (h : Primrec f) :
    Uniform fun D n => D.unary h (x D n) := by
  obtain ⟨p,e⟩ := a
  exact ⟨.prim h p,fun D n => congrArg (D.unary h) (e D n)⟩

theorem binary (a : Uniform x) (b : Uniform y) {f : ℕ → ℕ → ℕ} (h : Primrec₂ f) :
    Uniform fun D n => D.binary h (x D n) (y D n) := by
  obtain ⟨p,e⟩ := a
  obtain ⟨q,d⟩ := b
  exact ⟨.bin h p q,fun D n => congrArg₂ (D.binary h) (e D n) (d D n)⟩

theorem pair (a : Uniform x) (b : Uniform y) :
    Uniform fun D n => D.pair (x D n) (y D n) := a.binary b Primrec₂.natPair

theorem left (a : Uniform x) : Uniform fun D n => D.left (x D n) :=
  a.unary (Primrec.fst.comp Primrec.unpair)

theorem right (a : Uniform x) : Uniform fun D n => D.right (x D n) :=
  a.unary (Primrec.snd.comp Primrec.unpair)

theorem cell (a : Uniform x) (b : Uniform y) :
    Uniform fun D n => D.cell (x D n) (y D n) :=
  (num 1).pair (a.pair (a.binary b SatLang.clip_pr))

theorem put (a : Uniform x) (b : Uniform y) (c : Uniform z) :
    Uniform fun D n => D.put (x D n) (y D n) (z D n) :=
  (a.pair b).binary c writePr

theorem tv (a : Uniform x) (b : Uniform y) :
    Uniform fun D n => D.tv (x D n) (y D n) :=
  a.binary b SatLang.termVal_pr

end Uniform

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
