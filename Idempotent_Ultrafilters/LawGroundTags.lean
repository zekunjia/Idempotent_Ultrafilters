module

public import Idempotent_Ultrafilters.LawLayoutComplete
public import Idempotent_Ultrafilters.LawLiteralMain

/-! # Ground coding of arbitrary well-founded families of Borel tests -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground

open ForcingName Set Words External
open scoped Classical

variable {N : Set V} {k : ℕ} {i j : Env k → ℕ} {F : External.Family}

set_option synthInstance.maxSize 512

/-- A path-labelled Borel code. A coordinate consists of a term path,
a numerical argument, and a path inside the Boolean tree. No circuit
addresses, directory or compilation data are included. -/
noncomputable def symbol : Tree ℕ → ℕ
  | .zero => Nat.pair 0 0
  | .bit w => Nat.pair 1 (numbers w)
  | .nor _ => Nat.pair 2 0
  | .ask n => Nat.pair 3 n

noncomputable def labels (f : External.Family) : V :=
  omegaGraph fun a => nat (symbol (nodeAt f a))

theorem extend_eq (a b : ℕ) : Encoding.extend a b = Nat.pair b (a-1) + 1 + 1 := by
  have e : Encodable.encode (Encoding.path a) = a - 1 := by
    cases a with
    | zero => rfl
    | succ n =>
      obtain ⟨l,hl,eq⟩ := Denumerable.denumerable_list_aux (α := ℕ) n
      change Encodable.decode (α := List ℕ) n = some l at hl
      rw [Encoding.path,hl]
      exact eq
  rw [Encoding.extend,Encodable.encode_list_cons,e]
  rfl

theorem extend_term (h : TransitiveZF N) (a : Number N i) (b : Number N j) :
    Number N fun u => Encoding.extend (i u) (j u) := by
  simp only [extend_eq]
  exact ((pair_term h b (back_term h a)).succ h).succ h

theorem twice (h : TransitiveZF N) (a : Number N i) :
    Number N fun u => 2 * i u := by
  simp only [two_mul]
  exact plus h a a

theorem four (h : TransitiveZF N) (a : Number N i) (c : ℕ) :
    Number N fun u => 4 * i u + c := by
  simp only [show (4 : ℕ) = 2 * 2 by decide,mul_assoc]
  exact plus h (twice h (twice h a)) (constant h c)

variable {f : Env k → External.Family}

theorem tag_parts (h : TransitiveZF N) (m : Term N fun u => labels (f u)) (a : Number N i) :
    (Number N fun u => (symbol (nodeAt (f u) (i u))).unpair.1) ∧
    Number N fun u => (symbol (nodeAt (f u) (i u))).unpair.2 := by
  have e := (m.readAt a h).num h
  simp only [labels,readAt_graph,num_nat] at e
  exact split_term h e

theorem loc (h : TransitiveZF N) (m : Term N fun u => labels (f u)) (a : Number N i) :
    Number N fun u => address (location (f u) (i u)) := by
  obtain ⟨t,p⟩ := tag_parts h m a
  have b := branch (eq_term h t 3) ((twice h p).succ h) (four h a 6)
  have e (F : External.Family) (x : ℕ) : address (location F x) =
      if (symbol (nodeAt F x)).unpair.1 = 3 then 2 * (symbol (nodeAt F x)).unpair.2 + 1
      else 4*x+6 := by
    unfold location
    cases nodeAt F x <;> simp [symbol,address]
  simp only [e]
  exact b

end Idempotent_Ultrafilters.Universe.Mass.FiniteSearch.Circuit.Layout.Ground
