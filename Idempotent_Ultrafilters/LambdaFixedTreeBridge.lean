module

public import Idempotent_Ultrafilters.LambdaFixedTree

/-! # Agreement of numerical and path-based finite-tree evaluation -/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.FixedTree

open Internal.FiniteTree

def decode (n : ℕ) : List Internal.Word := (strings n).map Word.word

theorem decode_pr : Primrec decode :=
  Primrec.list_map (g := fun _ i => Word.word i) strings_pr (word_pr'.to₂)
where
  word_pr' : Primrec (fun p : ℕ × ℕ => Word.word p.2) := Word.word_pr.comp Primrec.snd

theorem decode_surjective : Function.Surjective decode := by
  intro l
  refine ⟨Encodable.encode (l.map Word.code),?_⟩
  simp [decode,strings,List.map_map,Function.comp_def]

def address (t : ℕ) (p : Path) := p.foldl child t

theorem address_pr : Primrec₂ address :=
  (Primrec.list_foldl (h := fun _ z => child z.1 z.2) Primrec.snd Primrec.fst
    (child_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂

def labels (c : ℕ → ℕ) (t : ℕ) : Labels := fun p => c (address t p)

theorem leaf_iff {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1) (n : ℕ) :
    matchesLeaf x n ↔ leaf decode n {i | x i = 1} := by
  unfold matchesLeaf leaf
  have len : (decode n).length = size n := List.length_map Word.word
  rw [len]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  have e : (decode n).getI j = Word.word (entry n j) := by
    unfold decode entry
    rw [List.getI_eq_getElem _ (by simpa only [List.length_map,size] using hj),
      List.getElem_map,List.getI_eq_getElem _ hj]
    rfl
  rw [e]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  change x i = ((Word.word (entry n j)).getI i).toNat ↔
    ((Word.word (entry n j)).getI i = true ↔ x i = 1)
  have := hx i
  cases (Word.word (entry n j)).getI i <;> simp
  omega

theorem evaluate_iff {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1) (k : ℕ) (c : ℕ → ℕ) (t : ℕ) :
    evaluate k c x t ↔ Internal.FiniteTree.evaluate decode k (labels c t) {i | x i = 1} := by
  induction k generalizing t with
  | zero => exact leaf_iff hx (c t)
  | succ k ih =>
    have step (i : ℕ) : evaluate k c x (child t i) ↔
        Internal.FiniteTree.evaluate decode k (Internal.FiniteTree.child (labels c t) i)
          {i | x i = 1} := ih (child t i)
    exact or_congr (and_congr Iff.rfl (exists_congr step))
      (and_congr Iff.rfl (forall_congr' step))

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.FixedTree
