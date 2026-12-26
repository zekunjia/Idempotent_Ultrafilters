module

public import Idempotent_Ultrafilters.ArithBase
public import Idempotent_Ultrafilters.ArithThin

/-!
# Arithmetical thinning of a relation

All tests for the preferred prefix and its least representatives use
only number quantification. Thus the diagonal and the row evaluations
are arithmetic whenever the old reservoir and the given relation are.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Arith.Rows

open Set

variable {D : Set ℕ} {P : ℕ × ℕ → Prop}
    {α : Type} [Primcodable α] {k x y : α → ℕ}

theorem infinite_test {F : α → Set ℕ} (hf : A fun p : α × ℕ => p.2 ∈ F p.1) :
    A fun a => (F a).Infinite := by
  have h : A fun a => ∀ i : ℕ, ∃ j ∈ F a, i < j := by
    apply A.all
    apply A.ex
    exact (hf.pre ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).conj
      (A.prim (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact h.congr fun _ => ⟨fun e => e.exists_gt,infinite_of_forall_exists_gt⟩

theorem agree_test (hp : A P) (hk : Primrec k) (hx : Primrec x) (hy : Primrec y) :
    A fun a => Agree P (k a) (x a) (y a) := by
  unfold Agree
  apply A.all
  exact (A.prim (Primrec.nat_lt.comp Primrec.snd (hk.comp Primrec.fst))).imp
    ((hp.pre (Primrec.snd.pair (hx.comp Primrec.fst))).iff
      (hp.pre (Primrec.snd.pair (hy.comp Primrec.fst))))

theorem positive_test (hd : A (fun i => i ∈ D)) (hp : A P) (hk : Primrec k)
    (hx : Primrec x) : A fun a => (Positive D P (k a) (x a)).Infinite := by
  apply infinite_test
  exact (hd.pre Primrec.snd).conj
    ((agree_test hp (hk.comp Primrec.fst) (hx.comp Primrec.fst) Primrec.snd).conj
      (hp.pre ((hk.comp Primrec.fst).pair Primrec.snd)))

theorem prefix_test (hd : A (fun i => i ∈ D)) (hp : A P) (hk : Primrec k)
    (hx : Primrec x) : A fun a => x a ∈ Prefix D P (k a) := by
  apply (hd.pre hx).conj
  apply A.all
  exact (A.prim (Primrec.nat_lt.comp Primrec.snd (hk.comp Primrec.fst))).imp
    ((hp.pre (Primrec.snd.pair (hx.comp Primrec.fst))).iff
      (positive_test hd hp Primrec.snd (hx.comp Primrec.fst)))

theorem bit_test (hd : A (fun i => i ∈ D)) (hp : A P) : A (Bit D P) := by
  unfold Bit
  apply infinite_test
  exact (prefix_test hd hp Primrec.fst Primrec.snd).conj hp

theorem diagonal_test (hd : A (fun i => i ∈ D)) (hp : A P) :
    A fun x => x ∈ Diagonal D P := by
  change A fun x => ∃ k, First D P k x
  apply A.ex
  unfold First
  apply (A.prim (Primrec.nat_le.comp Primrec.snd Primrec.fst)).conj
  apply (prefix_test hd hp Primrec.snd Primrec.fst).conj
  apply A.all
  exact (A.prim (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).imp
    ((prefix_test hd hp (Primrec.snd.comp Primrec.fst) Primrec.snd).imp
      (A.prim (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))

end Idempotent_Ultrafilters.Higher.Arith.Rows
