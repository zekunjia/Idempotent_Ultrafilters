module

public import Idempotent_Ultrafilters.OrdinalSeedRanks
public import Idempotent_Ultrafilters.FragmentFiltersAddition
public import Idempotent_Ultrafilters.SeedCode

/-! # Parameter-free recognition of one-real seed codes -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe

open ForcingName

namespace Fragment

variable {k : ℕ} {w t x c : Env k → V} {a b : Env k → Set ℕ}

theorem zip_code (ha : Expr fun v => real (a v)) (hb : Expr fun v => real (b v)) :
    Expr fun v => real (SeedCode.zip (a v) (b v)) := by
  unfold SeedCode.zip
  apply by_digits
  apply exNat
  have n := (top k).num.weaken
  have i := (top (k+1)).num
  have d := add i i
  exact (((n.eq d).congr fun _ _ _ => nat_inj.eq_iff).and
    (digit i ha.weaken.weaken)).or
    (((n.eq d.succ).congr fun _ _ _ => ⟨fun e => nat_inj e,fun e => congrArg nat e⟩).and
      (digit i hb.weaken.weaken))

open SeedCode

private theorem branch (hc : Expr c) (hw : Expr w) (ht : Expr t) (hx : Expr x) :
    Test fun M v => Branch M (Lists (c v)) (w v) (t v) (x v) := by
  unfold Branch
  apply exValue
  apply exValue
  apply exValue
  apply exValue
  apply exReal
  apply exReal
  have p := (top k).weaken.weaken.weaken.weaken.weaken
  have q := (top (k+1)).weaken.weaken.weaken.weaken
  have u := (top (k+2)).weaken.weaken.weaken
  have v := (top (k+3)).weaken.weaken
  have A := (top (k+4)).toReal.weaken
  have B := (top (k+5)).toReal
  have w' := hw.weaken.weaken.weaken.weaken.weaken.weaken
  have t' := ht.weaken.weaken.weaken.weaken.weaken.weaken
  have x' := hx.weaken.weaken.weaken.weaken.weaken.weaken
  have c' := hc.weaken.weaken.weaken.weaken.weaken.weaken
  exact (w'.eq ((Expr.nat 2).pair (p.pair q))).and ((t'.eq (zip_code A B)).and
    ((x'.eq (u.pair v)).and ((c'.relation p (A.pair u)).and (c'.relation q (B.pair v)))))

private theorem step_test (hc : Expr c) (hw : Expr w) (ht : Expr t) (hx : Expr x) :
    Test fun M v => Step M (Lists (c v)) (w v) (t v) (x v) :=
  ((hw.eq ((Expr.nat 0).pair hx)).and hx.ordinal).or
    (((hw.eq ((Expr.nat 1).pair (.nat 0))).and ((hx.eq ht).and (ht.sub .omega))).or
      (branch hc hw ht hx))

theorem seed_code (hw : Expr w) (ht : Expr t) (hx : Expr x) :
    Test fun M v => SeedCode M (w v) (t v) (x v) := by
  unfold SeedCode
  apply exValue
  have C := top k
  apply (C.relation hw.weaken (ht.weaken.pair hx.weaken)).and
  unfold Cert
  apply ball C
  apply exValue
  apply exValue
  apply exValue
  have z := (top (k+1)).weaken.weaken.weaken
  have u := (top (k+2)).weaken.weaken
  have a := (top (k+3)).weaken
  have b := top (k+4)
  exact ((u.pair (a.pair b)).eq z).and (step_test C.weaken.weaken.weaken.weaken u a b)

end Fragment

namespace OrdinalSeed

variable {M S : Set V} {k : ℕ} {w t x : Env k → V}

theorem seed_named (h : TransitiveZF M)
    (hw : Expr M S w) (ht : Expr M S t) (hx : Expr M S x) :
    Named M S fun v => SeedCode M (w v) (t v) (x v) := by
  have d := Fragment.seed_code (Fragment.top 2) (Fragment.top 1).weaken
    (Fragment.top 0).weaken.weaken
  apply Fragment.Test.instantiate d h
    (e := fun v => Fin.cons (w v) (Fin.cons (t v) (fun _ => x v)))
  intro i
  cases i using Fin.cases with
  | zero => exact hw
  | succ i =>
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_succ,Fin.cons_zero] using ht
    | succ _ => simpa only [Fin.cons_succ] using hx

theorem numbers (h : TransitiveZF M) : IncludesNumbers (hullOf M S) := by
  have c (a : V) (ha : a ∈ M) (d : Fragment.Expr (fun _ : Env 0 => a)) :
      a ∈ hullOf M S := by
    obtain ⟨φ,q⟩ := d.graph
    exact ⟨ha,((ParameterPack.formula φ).mono (Set.empty_subset _)).congr
      fun v hv => (Fragment.at_zf q h v hv).symm⟩
  exact ⟨c _ h.infinity Fragment.Expr.omega,fun n =>
    c _ (nat_mem_model h n) (Fragment.Expr.nat n)⟩

end OrdinalSeed
end Idempotent_Ultrafilters.Universe
