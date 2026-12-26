module

public import Idempotent_Ultrafilters.UniverseMarginals
public import Idempotent_Ultrafilters.RelSimulation

/-!
# The ordered product of binary endpoints in transitive ZF

All row sets, the set of large rows, and the pullback of the relation
are formed in the original domain. No extension of the ultrafilter to
external reals is required.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.BinarySplit

open ForcingName
open Idempotent_Ultrafilters.Binary

variable {M : Set V} {q u : Mixed.Family} {R : Set (ℕ × ℕ)}

/-- The ordinary set of ordered pairs corresponding to a relation. -/
noncomputable def grid (R : Set (ℕ × ℕ)) : V :=
  ZFSet.range fun p : R => ZFSet.pair (nat p.val.1) (nat p.val.2)

theorem mem_grid (i j : ℕ) : ZFSet.pair (nat i) (nat j) ∈ grid R ↔ (i,j) ∈ R := by
  rw [grid,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨s,t⟩,a⟩,e⟩
    obtain ⟨rfl,rfl⟩ := (show s = i ∧ t = j by
      simpa only [ZFSet.pair_inj,nat_inj.eq_iff] using e)
    exact a
  · exact fun a => ⟨⟨(i,j),a⟩,rfl⟩

def row (R : Set (ℕ × ℕ)) (i : ℕ) := {j | (i,j) ∈ R}

def rows (u : Mixed.Family) (R : Set (ℕ × ℕ)) := {i | row R i ∈ u}

/-- The outer coordinate is the first coordinate. -/
def ordered (u v : Mixed.Family) (R : Set (ℕ × ℕ)) := rows v R ∈ u

theorem row_term (h : TransitiveZF M) (hr : grid R ∈ M)
    {k : ℕ} {i : Env k → ℕ} (a : Number M i) :
    RealTerm M fun v => row R (i v) := by
  apply realAbstraction h
  exact ((Term.param hr).relation a.lift ((first M k).num h) h).congr fun _ _ => mem_grid _ _

theorem row_mem (h : TransitiveZF M) (hr : grid R ∈ M) (i : ℕ) : row R i ∈ reals M :=
  (row_term h hr (show Number M (fun _ : Env 0 => i) from Term.param (nat_mem_model h i))).closed
    Fin.elim0 (fun i => Fin.elim0 i)

theorem rows_mem (h : TransitiveZF M) (hr : grid R ∈ M) (hu : family u ∈ M) :
    rows u R ∈ reals M :=
  (realAbstraction h (fun _ : Env 0 => fun i => row R i ∈ u)
    (((row_term h hr ((first M 0).num h)).mem (Term.param hu)).congr
      fun _ _ => mem_family)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem pull_mem (h : TransitiveZF M) (hr : grid R ∈ M) :
    {m | (low m,high m) ∈ R} ∈ reals M := by
  have i := (first M 0).num h
  exact (realAbstraction h (fun _ : Env 0 => fun m => (low m,high m) ∈ R)
    (((Term.param hr).relation (low_number h i) (high_number h i) h).congr
      fun _ _ => mem_grid _ _)).closed Fin.elim0 (fun i => Fin.elim0 i)

theorem push_mem (h : TransitiveZF M) (hq : family q ∈ M) {f : ℕ → ℕ} (hf : MapCode M f) :
    family (pushFamily M f q) ∈ M :=
  byRule h (fun A => f ⁻¹' A ∈ q)
    (((preimage_term h hf ((first M 0).toReal h)).mem (Term.param hq)).congr
      fun _ _ => mem_family)

/-- This part does not require freeness: a principal idempotent can only
be supported at zero. -/
theorem multiples (h : TransitiveZF M) (hq : Rel.IsUF M q)
    (hi : Mixed.IdempotentOn (reals M) q) {d : ℕ} (hd : 0 < d) :
    {m : ℕ | d ∣ m} ∈ q := by
  by_cases hf : Mixed.FreeOn (reals M) q
  · exact multiple_mem h hf hi hd
  obtain ⟨n,rfl⟩ := hq.of_not_free hf
  have s := Rel.point_self h n
  have e : n+n = n := ((hi _ s.1).mp s).2.2
  have nz : n = 0 := by omega
  exact ⟨by simpa only [Nat.dvd_iff_mod_eq_zero] using residue_real h hd,
    nz.symm ▸ dvd_zero d⟩

/-- Both coordinates are read in the given domain, with the second
coordinate in the inner ultrafilter. -/
theorem split (h : TransitiveZF M) (hq : family q ∈ M)
    (hf : Mixed.FreeOn (reals M) q) (hi : Mixed.IdempotentOn (reals M) q)
    (hr : grid R ∈ M) :
    ordered (pushFamily M low q) (pushFamily M high q) R ↔ {m | (low m,high m) ∈ R} ∈ q := by
  let A := {m | (low m,high m) ∈ R}
  have ha : A ∈ reals M := pull_mem h hr
  have hd := rows_mem h hr (push_mem h hq (high_mem h))
  have u := Rel.of_free hq hf
  have pos := positive_numbers h hf
  rw [hi _ ha]
  refine (and_iff_right hd).trans
    (u.agree pos (preimage_real h (low_mem h) hd) (trace_mem h hq ha) ?_)
  intro m hm
  have hn := row_mem h hr (low m)
  have large := multiple_mem h hf hi (d := 2 ^ (high m + 1)) (Nat.pow_pos (by decide))
  refine (and_iff_right hn).trans
    (u.agree (hf.inter pos large) (preimage_real h (high_mem h) hn) (shift_mem h ha m) ?_)
  intro t ht
  obtain ⟨a,b⟩ := split_add (Nat.ne_of_gt hm) (Nat.ne_of_gt ht.1) ht.2
  change (low m,high t) ∈ R ↔ (low (t+m),high (t+m)) ∈ R
  rw [a,b]

end Idempotent_Ultrafilters.Universe.BinarySplit
