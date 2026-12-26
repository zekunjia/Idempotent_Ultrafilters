module

public import Idempotent_Ultrafilters.LambdaWordCode

/-!
# Numerical operations for finite binary strings

The prefix decision has an accompanying bounded counterexample search.
Both the test and its witness are primitive recursive, so that a failed
comparison between strings of suitable lengths carries a specific
coordinate of disagreement.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Lambda.Henkin.Word

def length (p : ℕ) := (word p).length

def bit (p i : ℕ) := ((word p).getI i).toNat

theorem length_pr : Primrec length := Primrec.list_length.comp word_pr

theorem bit_pr : Primrec₂ bit :=
  ((Primrec.dom_bool Bool.toNat).comp
    (Primrec.list_getI.comp (word_pr.comp Primrec.fst) Primrec.snd)).to₂

theorem bit_le (p i : ℕ) : bit p i ≤ 1 := by
  unfold bit
  cases (word p).getI i <;> decide

/-- First bit mismatch, or the full length of the first word on agreement. -/
def diff (p q : ℕ) :=
  (List.range (length p)).findIdx fun i => !(bit p i == bit q i)

theorem diff_pr : Primrec₂ diff :=
  (Primrec.list_findIdx (p := fun x : ℕ × ℕ => fun i => !(bit x.1 i == bit x.2 i))
    (Primrec.list_range.comp (length_pr.comp Primrec.fst))
    (Primrec.not.comp (Primrec.beq.comp
      (bit_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (bit_pr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂

def extendsB (p q : ℕ) :=
  if length p ≤ length q ∧ diff p q = length p then 0 else 1

theorem extendsB_pr : Primrec₂ extendsB :=
  (Primrec.ite
    ((Primrec.nat_le.comp (length_pr.comp Primrec.fst) (length_pr.comp Primrec.snd)).and
      (Primrec.eq.comp diff_pr (length_pr.comp Primrec.fst)))
    (Primrec.const 0) (Primrec.const 1)).to₂

theorem diff_iff (p q : ℕ) :
    diff p q = length p ↔ ∀ i < length p, bit p i = bit q i := by
  simpa [diff] using List.findIdx_eq_length
    (xs := List.range (length p)) (p := fun i => !(bit p i == bit q i))

theorem extendsB_iff (p q : ℕ) :
    extendsB p q = 0 ↔ length p ≤ length q ∧ ∀ i < length p, bit p i = bit q i := by
  simp [extendsB,diff_iff]

theorem diff_spec (p q : ℕ) (le : length p ≤ length q) (bad : extendsB p q ≠ 0) :
    diff p q < length p ∧ bit p (diff p q) ≠ bit q (diff p q) := by
  have ne : diff p q ≠ length p :=
    fun e => bad ((extendsB_iff _ _).mpr ⟨le,(diff_iff _ _).mp e⟩)
  let t := fun i => !(bit p i == bit q i)
  let l := List.range (length p)
  have lt : l.findIdx t < l.length :=
    lt_of_le_of_ne List.findIdx_le_length (by simpa only [l,t,diff,List.length_range] using ne)
  refine ⟨by simpa only [l,t,diff,List.length_range] using lt,?_⟩
  have e := List.findIdx_getElem (w := lt)
  simpa [l,t,diff] using e

theorem extendsB_ext (p q : ℕ) : extendsB p q = 0 ↔ Internal.Ext (word p) (word q) := by
  rw [extendsB_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  change ((word p).getI i).toNat = ((word q).getI i).toNat ↔ _
  cases (word p).getI i <;> cases (word q).getI i <;> decide

def flip (k p : ℕ) := code (Internal.flip k (word p))

theorem flip_pr : Primrec₂ flip := by
  have hv : Primrec (fun a : (ℕ × ℕ) × ℕ => (word a.1.2).getI a.2) :=
    Primrec.list_getI.comp (word_pr.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact (code_pr.comp (Primrec.list_map
    (g := fun a : ℕ × ℕ => fun i =>
      if i < a.1 then (word a.2).getI i else !((word a.2).getI i))
    (Primrec.list_range.comp (length_pr.comp Primrec.snd))
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      hv (Primrec.not.comp hv)).to₂)).to₂

@[simp] theorem flip_twice (k p : ℕ) : flip k (flip k p) = p := by
  simp only [flip,word_code,Internal.flip_twice,code_word]

@[simp] theorem flip_length (k p : ℕ) : length (flip k p) = length p := by
  simp only [length,flip,word_code,Internal.flip_length]

theorem flip_bit (k p i : ℕ) (hi : i < length p) :
    bit (flip k p) i = if i < k then bit p i else 1 - bit p i := by
  rw [bit,flip,word_code,Internal.flip_bit k i hi,bit]
  split
  · rfl
  · cases (word p).getI i <;> rfl

theorem flip_ext (k p q : ℕ) (he : extendsB p q = 0) : extendsB (flip k p) (flip k q) = 0 := by
  rw [extendsB_ext,flip,flip,word_code,word_code]
  exact ((extendsB_ext _ _).mp he).flip k

def extend (p k : ℕ) :=
  code (word p ++ (List.range (k+1)).map (fun _ => false))

theorem extend_pr : Primrec₂ extend :=
  (code_pr.comp (Primrec.list_append.comp (word_pr.comp Primrec.fst)
    (Primrec.list_map (g := fun _ _ => false)
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const false).to₂))).to₂

theorem extend_spec (p k : ℕ) : extendsB p (extend p k) = 0 ∧ k < length (extend p k) := by
  rw [extendsB_ext,length,extend,word_code]
  unfold Internal.Ext
  refine ⟨⟨by simp,?_⟩,by simp; omega⟩
  intro i hi
  rw [List.getI_eq_getElem?_getD,List.getI_eq_getElem?_getD,List.getElem?_append_left hi]

end Idempotent_Ultrafilters.Higher.Lambda.Henkin.Word
