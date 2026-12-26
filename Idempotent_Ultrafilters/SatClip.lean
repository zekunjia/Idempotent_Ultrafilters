module

public import Idempotent_Ultrafilters.SatForm
public import Idempotent_Ultrafilters.SatWrite

/-! # Restricting finite assignments along immediate subformulas -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Internal.SatLang

open Encodable Denumerable

def clip (p s : ℕ) := pack (vars p) (read s)

theorem clip_pr : Primrec₂ clip :=
  (pack_pr (vars_pr.comp Primrec.fst) (f := fun x => read x.2)
    (read_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem read_clip {i p : ℕ} (s : ℕ) (h : i ∈ vars p) : read (clip p s) i = read s i :=
  pack_get _ _ _ h

theorem read_write (s i m j : ℕ) :
    read (write s i m) j = if j = i then m else read s j := get_write _ _ _ _

theorem clip_sub {p q : ℕ} (s : ℕ) (h : vars p ⊆ vars q) :
    clip p (clip q s) = clip p s :=
  pack_congr fun _ e => read_clip s (h e)

@[simp] theorem clip_self (p s : ℕ) : clip p (clip p s) = clip p s := clip_sub s fun _ e => e

@[simp] theorem clip_neg (p s : ℕ) : clip p (clip (neg p) s) = clip p s :=
  clip_sub s (by simp)

@[simp] theorem clip_left (p q s : ℕ) : clip p (clip (both p q) s) = clip p s :=
  clip_sub s (by simp)

@[simp] theorem clip_right (p q s : ℕ) : clip q (clip (both p q) s) = clip q s :=
  clip_sub s (by simp)

@[simp] theorem clip_quant (i p s m : ℕ) :
    clip p (write (clip (quant i p) s) i m) = clip p (write s i m) := by
  apply pack_congr
  intro j e
  rw [read_write,read_write]
  by_cases a : j = i
  · simp [a]
  simp [a,read_clip s (show j ∈ vars (quant i p) by simp [e,a])]

end Idempotent_Ultrafilters.Higher.Internal.SatLang
