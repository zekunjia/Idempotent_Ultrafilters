module

public import Idempotent_Ultrafilters.RawStep

/-! # Soundness of set-coded comparisons -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Site

open ForcingName

variable {M : Set V} {P : Type} [Preorder P] (S : Site M P)

theorem equal_iff (x y : V) (p : P) :
    S.equal p x y ↔
      (∀ i : S.Edges x, ∀ q ≤ p, q ≤ i.1 → ∃ r ≤ q, ∃ j : S.Edges y,
        r ≤ j.1 ∧ S.equal r (S.target i) (S.target j)) ∧
      (∀ j : S.Edges y, ∀ q ≤ p, q ≤ j.1 → ∃ r ≤ q, ∃ i : S.Edges x,
        r ≤ i.1 ∧ S.equal r (S.target i) (S.target j)) := by
  unfold equal
  rw [S.unpack_eq x,S.unpack_eq y,Name.forces_equal]

theorem sound (h : TransitiveZF M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (p : P) :
    S.certified (S.code p) x y → S.equal p x y := by
  induction x using wf.induction generalizing y p with
  | h x ih =>
    rintro ⟨t,ht,hs,he⟩
    have e := hs _ (S.point p) x hx y hy he
    apply (S.equal_iff x y p).mpr
    constructor
    · intro i q hq hi
      obtain ⟨r,hr,j,hj,hij⟩ := (S.match_iff h hx hy _ _).mp e.1 i q hq hi
      exact ⟨r,hr,j,hj,ih _ (S.descending i) (child_inside h hx (S.edge i))
        (child_inside h hy (S.edge j)) r ⟨_,ht,hs,hij⟩⟩
    · intro j q hq hj
      obtain ⟨r,hr,i,hi,hij⟩ := (S.match_iff h hy hx _ _).mp e.2 j q hq hj
      exact ⟨r,hr,i,hi,ih _ (S.descending i) (child_inside h hx (S.edge i))
        (child_inside h hy (S.edge j)) r ⟨_,ht,hs,hij⟩⟩
end Idempotent_Ultrafilters.Universe.Site
