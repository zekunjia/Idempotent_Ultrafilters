module

public import Idempotent_Ultrafilters.LambdaFixedTreeBridge
public import Idempotent_Ultrafilters.RecursiveCompile

/-! # Single-coordinate tests as finite lists of binary words

A literal at position `i` is the union of all cylinders with the
prescribed last bit and all possible choices at the preceding positions.
This translation does not add a level to a tree.
-/

@[expose] public section

namespace Idempotent_Ultrafilters.Higher.Tree.Full

open Internal (Along Word)
open Lambda.Henkin.FixedTree

def double (l : List Word) : List Word :=
  l.map (false :: ·) ++ l.map (true :: ·)

def literals (b : Bool) : ℕ → List Word := Nat.rec [[b]] (fun _ l => double l)

private theorem literals_pr (b : Bool) : Primrec (literals b) := by
  have side (a : Bool) : Primrec fun l : List Word => l.map (a :: ·) :=
    Primrec.list_map (g := fun _ w => a :: w) Primrec.id
      (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂
  have both : Primrec double := Primrec.list_append.comp (side false) (side true)
  exact Primrec.nat_rec₁ [[b]] (both.comp Primrec.snd).to₂

private theorem along_cons (b : Bool) (w : Word) (X : Set ℕ) :
    Along (b :: w) X ↔ (b = true ↔ 0 ∈ X) ∧ Along w {i | i+1 ∈ X} := by
  constructor
  · exact fun h => ⟨h 0 (Nat.zero_lt_succ _),fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h,g⟩ (_|i) hi
    · exact h
    exact g i (Nat.lt_of_succ_lt_succ hi)

private theorem literal_iff (b : Bool) (i : ℕ) (X : Set ℕ) :
    (∃ w ∈ literals b i, Along w X) ↔ (b = true ↔ i ∈ X) := by
  induction i generalizing X with
  | zero =>
    change (∃ w ∈ [[b]], Along w X) ↔ _
    simp [along_cons, show ∀ Y, Along [] Y by simp [Internal.Along]]
  | succ i ih =>
    change (∃ w ∈ double (literals b i), Along w X) ↔ _
    rw [← show (∃ w ∈ literals b i, Along w {j | j+1 ∈ X}) ↔ (b = true ↔ i+1 ∈ X) from
      ih {j | j+1 ∈ X}]
    constructor
    · rintro ⟨w,hw,h⟩
      rcases List.mem_append.mp hw with l|r
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp l
        exact ⟨u,hu,((along_cons _ _ _).mp h).2⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp r
      exact ⟨u,hu,((along_cons _ _ _).mp h).2⟩
    · rintro ⟨u,hu,h⟩
      by_cases a : 0 ∈ X
      · exact ⟨true :: u,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨u,hu,rfl⟩)),
          (along_cons _ _ _).mpr ⟨by simp [a],h⟩⟩
      exact ⟨false :: u,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨u,hu,rfl⟩)),
        (along_cons _ _ _).mpr ⟨by simp [a],h⟩⟩

def expand (n : ℕ) : List Word :=
  if n = 0 then [[]] else if n = 1 then [] else
    let p := (n-2).unpair
    if p.2 = 0 then literals false p.1 else literals true p.1

private theorem expand_pr : Primrec expand := by
  have u := Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2))
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const [[]])
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const [])
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp u) (Primrec.const 0))
        ((literals_pr false).comp (Primrec.fst.comp u))
        ((literals_pr true).comp (Primrec.fst.comp u))))

def leafLabel (n : ℕ) := Encodable.encode ((expand n).map Lambda.Henkin.Word.code)

theorem leafLabel_pr : Primrec leafLabel :=
  Primrec.encode.comp (Primrec.list_map (g := fun _ => Lambda.Henkin.Word.code) expand_pr
    (Lambda.Henkin.Word.code_pr.comp Primrec.snd).to₂)

theorem leafLabel_iff {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1) (n : ℕ) :
    matchesLeaf x (leafLabel n) ↔ leaf n (zeros x) := by
  rw [leaf_iff hx]
  have dec : decode (leafLabel n) = expand n := by
    simp [decode, strings, leafLabel, List.map_map, Function.comp_def]
  have index : Internal.FiniteTree.leaf decode (leafLabel n) {i | x i = 1} ↔
      ∃ w ∈ expand n, Along w {i | x i = 1} := by
    rw [Internal.FiniteTree.leaf, dec]
    constructor
    · rintro ⟨i,hi,h⟩
      rw [List.getI_eq_getElem _ hi] at h
      exact ⟨_,List.getElem_mem hi,h⟩
    · rintro ⟨w,hw,h⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
      exact ⟨i,hi,by rw [List.getI_eq_getElem _ hi]; exact h⟩
  rw [index]
  match n with
  | 0 => simp [expand, leaf, Internal.Along]
  | 1 => simp [expand, leaf]
  | n+2 =>
    have := hx n.unpair.1
    by_cases h : n.unpair.2 = 0 <;> simp [expand, h, literal_iff, leaf, zeros] <;> omega

end Idempotent_Ultrafilters.Higher.Tree.Full
