module

public import Idempotent_Ultrafilters.LambdaMuxBase
public import Idempotent_Ultrafilters.LambdaPredTransferOps

/-! # Uniform families of prefix programs over arbitrary assignments -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {Γ Δ Θ : Ctx} {σ τ : Ty}

open Internal.Truth (Program Expr)
open Internal.Jump.Prefix Encodable Denumerable

structure Block where
  form : ℕ → Expr
  eff : Primrec fun i => (form i).code

namespace Block

def fixed (p : Expr) : Block := ⟨fun _ => p, Primrec.const _⟩
def stages (p q : Expr) : Block := ⟨p.unfoldFrom q,p.from_primrec q⟩
def fill (b : Block) (p : Expr) : Block where
  form i := p.subst (b.form i)
  eff := (p.insert_primrec.comp b.eff).of_eq fun _ => Expr.insert_code _ _

def size (b : Block) (i : ℕ) := (b.form i).code.length
def put (b : Block) (i l : ℕ) := encode ((b.form i).code ++ ofNat Program l)

theorem size_pr (b : Block) : Primrec b.size := Primrec.list_length.comp b.eff

theorem put_pr (b : Block) : Primrec₂ b.put :=
  (Primrec.encode.comp (Primrec.list_append.comp (b.eff.comp Primrec.fst)
    ((Primrec.ofNat Program).comp Primrec.snd))).to₂

variable {C : Frame}

def len (b : Block) (i : C.Num) := C.unary b.size_pr i
def add (b : Block) (i l : C.Num) := C.binary b.put_pr i l
def loc (b : Block) (i l z : C.Num) := C.pair (b.add (C := C) i l) z

def start (b : Block) (i : C.Num) := b.loc (C := C) i C.zero

theorem computes {y : ℕ → C.Num} {i l z : (ℕ → ℕ) → ℕ} {a b c : C.Num}
    (d : Block) (hi : C.Computes y i a) (hl : C.Computes y l b) (hz : C.Computes y z c) :
    C.Computes y (fun x => addr ((d.form (i x)).code ++ ofNat Program (l x)) (z x))
      (d.loc (C := C) a b c) :=
  (hi.binary hl d.put_pr).binary hz Primrec₂.natPair

theorem tag_eq (b : Block) {k : ℕ}
    (h : ∀ i, ∃ a l, (b.form i).code = (k,a)::l) (i l z : C.Num) :
    C.unary tag_pr (b.loc (C := C) i l z) = C.numeral k := by
  let y := Frame.args3 i l z
  have a := Frame.Computes.var C y
  apply (((b.computes (a 0) (a 1) (a 2)).unary tag_pr).eq (Frame.Computes.num C y k)).valid
  intro x
  obtain ⟨v,s,e⟩ := h (x 0)
  rw [e,List.cons_append,tag_addr]

end Block

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
