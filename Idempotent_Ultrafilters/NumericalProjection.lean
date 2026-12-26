module

public import Idempotent_Ultrafilters.LambdaRegister
public import Mathlib.Computability.Primrec.List

/-!
# Numerical projection using one polynomial oracle query

The query needs only addition, multiplication, and existential quantification.
An external primitive recursive reindexing of its oracle inputs converts the
polynomial pairing to the internal register pairing, even at nonstandard indices.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

def reindex (n : ℕ) : ℕ :=
  let k := n.sqrt
  let i := n - k * k
  Nat.pair i (k - i)

theorem reindex_pr : Primrec reindex := by
  have s := Primrec.nat_sqrt
  have a := Primrec.nat_sub.comp Primrec.id (Primrec.nat_mul.comp s s)
  exact Primrec₂.natPair.comp a (Primrec.nat_sub.comp s a)

theorem reindex_eq (i j : ℕ) :
    reindex ((i + j) * (i + j) + i) = Nat.pair i j := by
  have h := Nat.sqrt_add_eq (i+j) (show i ≤ (i+j)+(i+j) by omega)
  simp only [reindex,h,Nat.add_sub_cancel_left]

variable (C : Frame)

def polynomial (i j : C.Num) : C.Num :=
  let s := C.binary Primrec.nat_add i j
  C.binary Primrec.nat_add (C.binary Primrec.nat_mul s s) i

private theorem polynomial_pair (i j : C.Num) :
    C.unary reindex_pr (C.polynomial i j) = C.pair i j := by
  have a := Computes.var C (args2 i j) 0
  have b := Computes.var C (args2 i j) 1
  have s := a.binary b Primrec.nat_add
  have t := (s.binary s Primrec.nat_mul).binary a Primrec.nat_add
  exact ((t.unary reindex_pr).eq (a.binary b Primrec₂.natPair)).valid
    fun x => reindex_eq (x 0) (x 1)

/-- Projection on the register pairing follows from a single fixed query
uniformly in a real parameter. -/
theorem projection
    (h : ∀ a : C.Real, ∃ t : C.Real, ∀ i, C.read t i = C.zero ↔
      ∃ j, C.read a (C.polynomial i j) = C.zero) :
    ∀ f : C.Real, ∃ g : C.Real, ∀ i, C.read g i = C.zero ↔
      ∃ j, C.read f (C.pair i j) = C.zero := by
  intro f
  obtain ⟨v,hv⟩ := C.identity
  obtain ⟨r,hr⟩ := C.pointwise reindex_pr v
  obtain ⟨a,ha⟩ := C.compose f r
  obtain ⟨t,ht⟩ := h a
  refine ⟨t,fun i => (ht i).trans (exists_congr fun j => ?_)⟩
  simp only [ha,hr,hv,id_eq,C.polynomial_pair]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
