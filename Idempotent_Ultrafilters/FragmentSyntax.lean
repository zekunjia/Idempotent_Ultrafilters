module

public import Idempotent_Ultrafilters.FragmentNumbers
public import Idempotent_Ultrafilters.UniformWellFormed

/-!
# Absolute recognition of first-order syntax

The local parsing test is sound by descent in the rank of a putative
syntax tree. Completeness needs only the finite list of closure rules
for the grammar. Those rules transfer in one sentence, uniformly in
the arity, and then external induction gives certificates for all codes.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Fragment

open ForcingName Bounded Filter

variable {M : Set V} {k n : ℕ} {s r x y : Env k → V} {i : Env k → ℕ}

theorem Expr.tag (p : ℕ) (a : Expr x) (b : Expr y) :
    Expr fun v => Bounded.tag p (x v) (y v) :=
  (Expr.nat p).pair (a.pair b)

private theorem node (hs : Expr s) (hi : Expr (fun v => nat (i v))) (hr : Expr r) :
    Test fun M v => Node M (s v) (i v) (r v) := by
  unfold Node
  apply exValue
  apply exValue
  have a := (top k).weaken
  have b := top (k+1)
  have j := hi.weaken.weaken
  have t := hs.weaken.weaken
  have z := hr.weaken.weaken
  apply Test.or
  · exact (a.mem j).and ((b.mem j).and
      ((z.eq (Expr.tag 0 a b)).or (z.eq (Expr.tag 1 a b))))
  apply Test.or
  · exact (z.eq (Expr.tag 2 a (Expr.nat 0))).and (t.relation j a)
  apply Test.or
  · exact (z.eq (Expr.tag 3 a b)).and ((t.relation j a).and (t.relation j b))
  exact (z.eq (Expr.tag 4 a (Expr.nat 0))).and (t.relation j.succ a)

private theorem grammar (hs : Expr s) : Test fun M v => Grammar M (s v) := by
  unfold Grammar
  apply allNat
  apply allValue
  have t := hs.weaken.weaken
  have j := (top k).num.weaken
  have a := top (k+1)
  exact (t.relation j a).imp (node t j a)

theorem parses (hi : Expr (fun v => nat (i v))) (hr : Expr r) :
    Test fun M v => Parses M (i v) (r v) := by
  unfold Parses
  apply exValue
  exact (grammar (top k)).and ((top k).relation hi.weaken hr.weaken)

private def HasCode (M : Set V) (n : ℕ) (r : V) := r ∈ M ∧ Parses M n r

private theorem hasCode (hi : Expr (fun v => nat (i v))) (hr : Expr r) :
    Test fun M v => HasCode M (i v) (r v) := by
  apply (parses hi hr).congr'
  filter_upwards [hr.closed] with _ closed v hv
  exact ⟨fun e => ⟨closed v hv,e⟩,And.right⟩

private theorem HasCode.sound {r : V} (e : HasCode M n r) :
    ∃ φ : Formula n, code φ = r := by
  obtain ⟨hr,S,_,g,d⟩ := e
  exact parse_sound g hr d

private theorem coded (h : TransitiveZF M) (φ : Formula n) : HasCode M n (code φ) :=
  ⟨(code_tag φ).mem h,formula_parses h φ⟩

private def Rules (M : Set V) (n : ℕ) (x y : V) :=
  (x ∈ nat n → y ∈ nat n → HasCode M n (tag 0 x y) ∧ HasCode M n (tag 1 x y)) ∧
  (HasCode M n x → HasCode M n (tag 2 x (nat 0)) ∧
    (HasCode M n y → HasCode M n (tag 3 x y))) ∧
  (HasCode M (n+1) x → HasCode M n (tag 4 x (nat 0)))

private theorem rules (hi : Expr (fun v => nat (i v))) (a : Expr x) (b : Expr y) :
    Test fun M v => Rules M (i v) (x v) (y v) := by
  apply Test.and
  · exact (a.mem hi).imp ((b.mem hi).imp
      ((hasCode hi (Expr.tag 0 a b)).and (hasCode hi (Expr.tag 1 a b))))
  apply Test.and
  · exact (hasCode hi a).imp ((hasCode hi (Expr.tag 2 a (Expr.nat 0))).and
      ((hasCode hi b).imp (hasCode hi (Expr.tag 3 a b))))
  exact (hasCode (i := fun v => i v + 1) hi.succ a).imp
    (hasCode hi (Expr.tag 4 a (Expr.nat 0)))

private theorem rules_zf (h : TransitiveZF M) (n : ℕ) (x y : V) : Rules M n x y := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    obtain ⟨i,hi,rfl⟩ := mem_nat_iff.mp a
    obtain ⟨j,hj,rfl⟩ := mem_nat_iff.mp b
    exact ⟨coded h (Formula.eq ⟨i,hi⟩ ⟨j,hj⟩),coded h (Formula.mem ⟨i,hi⟩ ⟨j,hj⟩)⟩
  · intro a
    obtain ⟨φ,rfl⟩ := a.sound
    refine ⟨coded h φ.neg,?_⟩
    intro b
    obtain ⟨ψ,rfl⟩ := b.sound
    exact coded h (φ.and ψ)
  · intro a
    obtain ⟨φ,rfl⟩ := a.sound
    exact coded h φ.ex

private theorem all_codes : ∀ᶠ M in fragments, ∀ n, ∀ φ : Formula n, HasCode M n (code φ) := by
  have t : Test fun M (_ : Env 0) => ∀ n, ∀ x ∈ M, ∀ y ∈ M, Rules M n x y := by
    apply allNat
    apply allValue
    apply allValue
    exact rules (top 0).num.weaken.weaken (top 1).weaken (top 2)
  have a := t.transfer fun _ h _ _ i x _ y _ => rules_zf h i x y
  have w : Expr (fun _ : Env 0 => ZFSet.omega) := Expr.omega
  filter_upwards [a,w.closed,down] with M step om tr n φ
  have numIn (i : ℕ) : nat i ∈ M := tr (om Fin.elim0 (fun i => Fin.elim0 i)) (nat_mem_omega i)
  have r := step Fin.elim0 (fun i => Fin.elim0 i)
  induction φ with
  | @eq n i j =>
    exact ((r n _ (numIn i.val) _ (numIn j.val)).1
      (nat_mem.mpr i.isLt) (nat_mem.mpr j.isLt)).1
  | @mem n i j =>
    exact ((r n _ (numIn i.val) _ (numIn j.val)).1
      (nat_mem.mpr i.isLt) (nat_mem.mpr j.isLt)).2
  | @neg n φ ih => exact ((r n _ ih.1 _ (numIn 0)).2.1 ih).1
  | @and n φ ψ ih jh => exact ((r n _ ih.1 _ jh.1).2.1 ih).2 jh
  | @ex n φ ih => exact (r n _ ih.1 _ (numIn 0)).2.2 ih

theorem codes_mem : ∀ᶠ M in fragments, ∀ n, ∀ φ : Formula n, code φ ∈ M :=
  all_codes.mono fun _ h n φ => (h n φ).1

/-- Uniformity here includes both the candidate code and its arity. -/
theorem wellFormed (hi : Expr (fun v => nat (i v))) (hr : Expr r) :
    Test fun _ v => ∃ φ : Formula (i v), code φ = r v := by
  apply (hasCode hi hr).congr'
  filter_upwards [all_codes] with M e v _
  refine ⟨HasCode.sound,?_⟩
  rintro ⟨φ,d⟩
  rw [← d]
  exact e _ φ

end Idempotent_Ultrafilters.Universe.Fragment
