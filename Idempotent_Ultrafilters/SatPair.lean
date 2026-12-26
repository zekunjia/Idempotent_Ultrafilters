module

public import Idempotent_Ultrafilters.SatBasic

/-! # Defining the graph of pairing with elementary arithmetic atoms -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame

variable {indexed : Bool}

variable {C : Frame indexed} [C.SyntaxLaws] {A : C.Num → Prop} {T : C.Real}

theorem Basic.pair {f g k : C.Num → C.Num} (a : C.Basic f) (b : C.Basic g) (d : C.Basic k)
    (h : C.Clauses A T) : Build T (fun _ s => C.pair (f s) (g s) = k s) := by
  have test := a.lt b h
  have first := ((b.mul b).add a).eq d h
  have second := (((a.mul a).add a).add b).eq d h
  refine (((test.and (first.neg h) h).neg h).and
    (((test.neg h).and (second.neg h) h).neg h) h).congr ?_
  intro _ s
  cases indexed with
  | false => exact C.syntaxRules.pairGraph (f s) (g s) (k s) C.zero
  | true =>
    have x := Computes.var C (args3 (f s) (g s) (k s)) 0
    have y := Computes.var C (args3 (f s) (g s) (k s)) 1
    have z := Computes.var C (args3 (f s) (g s) (k s)) 2
    have l := ((y.binary y Primrec.nat_mul).binary x Primrec.nat_add).eq z
    have r := (((x.binary x Primrec.nat_mul).binary x Primrec.nat_add).binary y Primrec.nat_add).eq z
    have v := x.lt y
    apply (((v.and l.neg).neg.and (v.neg.and r.neg).neg).iff
      ((x.binary y Primrec₂.natPair).eq z)).valid
    intro u
    by_cases e : u 0 < u 1 <;> simp [Nat.pair, e]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Frame
