module

public import Idempotent_Ultrafilters.CodeWordBase
public import Idempotent_Ultrafilters.CodeName

/-! # A second-order definition of the serialization graph -/

@[expose] public section

namespace Idempotent_Ultrafilters.Constructible.D

variable {A : Type} {c : Ctx A} {H : A → Set (Name ℕ × Tokens × Tokens)}

private theorem write_base (hh : S c H) {i : A → ℕ} {φ : A → Form} {l : A → Tokens}
    (hi : T c i) (hf : T c φ) (hl : T c l) :
    D c fun a => (Name.base (i a) (φ a),l a,(i a,(φ a).number + 1) :: l a) ∈ H a :=
  ((hi.base hf).pair (hl.pair ((hi.pair (hf.encode.add (T.const 1))).cons hl))).mem hh

private theorem write_arg (hh : S c H) {s t : A → Name ℕ} {i : A → ℕ}
    {x y z : A → Tokens} (hs : T c s) (ht : T c t) (hi : T c i)
    (hx : T c x) (hy : T c y) (hz : T c z) :
    D c fun a => (s a).level = i a → (t a,x a,y a) ∈ H a → (s a,y a,z a) ∈ H a →
      (Name.arg (s a) (t a),x a,(i a,0) :: z a) ∈ H a :=
  (level hs hi).imp (((ht.pair (hx.pair hy)).mem hh).imp
    (((hs.pair (hy.pair hz)).mem hh).imp
      (((hs.arg ht).pair (hx.pair ((hi.pair (T.const 0)).cons hz))).mem hh)))

theorem write_closed (hh : S c H) : D c fun a => WriteClosed (H a) := by
  unfold WriteClosed
  apply D.conj
  · iterate 3 apply D.all
    exact write_base hh.num.num.num T.var.num.num T.var.num T.var
  · iterate 6 apply D.all
    exact write_arg hh.num.num.num.num.num.num T.var.num.num.num.num.num
      T.var.num.num.num.num T.var.num.num.num T.var.num.num T.var.num T.var

theorem word {t : A → Name ℕ} {l : A → Tokens} (ht : T c t) (hl : T c l) :
    D c fun a => (t a).word = l a := by
  simp only [word_iff]
  apply D.allSet
  exact (write_closed S.var).imp ((ht.set.pair (T.nil.pair hl.set)).mem S.var)

end Idempotent_Ultrafilters.Constructible.D
