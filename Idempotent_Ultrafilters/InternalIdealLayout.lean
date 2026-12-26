module

public import Idempotent_Ultrafilters.InternalIdealTails

/-! # Intrinsic checks on an instance-solution record -/

@[expose] public section

namespace Idempotent_Ultrafilters.Universe.Arrays

open ForcingName Set Words Binary
open scoped Classical

variable {M : Set V} {I : Instance} {z : V}

noncomputable def source (z : V) := asReal (readAt z 3)
noncomputable def labels (z : V) (i : ℕ) := num (readAt (readAt z 4) i)
noncomputable def triangle (z : V) (i j : ℕ) :=
  num (readAt (readAt (readAt z 5) i) j)

noncomputable def reprint (z : V) :=
  bundle (real (range (labels z))) (omegaGraph fun i => real (listed z i))
    (real {i | flag z i}) (real (source z)) (omegaGraph fun i => nat (labels z i))
    (omegaGraph fun i => omegaGraph fun j => nat (triangle z i j))

def Clean (z : V) :=
  (∀ i, 0 ∉ listed z i) ∧ ∀ i j, triangle z i j ≠ 0

def Closed (z : V) :=
  (∀ i, ∃ j, mask (listed z j) = mask (listed z i)ᶜ) ∧
  (∀ i s, s ≠ 0 → ∃ j, mask (listed z j) = mask (blockSection (listed z i) s)) ∧
  ∀ i j, ∃ k, mask (listed z k) = mask (listed z i ∩ listed z j)

def Positioned (z : V) :=
  (∀ i, labels z i ∈ source z) ∧ ∀ i j, i < j →
    labels z i < labels z j ∧ low (triangle z i j) = labels z i ∧
      high (triangle z i j) = labels z j

def Checked (M : Set V) (z : V) :=
  ∀ i t, Packet M (triangle z) i t →
    ∀ k, k ≤ i → (t ∈ listed z k ↔ flag z k)

def Valid (M : Set V) (z : V) :=
  z = reprint z ∧ Clean z ∧ Closed z ∧ Positioned z ∧ Checked M z

def BooleanRange (I : Instance) :=
  ∀ i j, I.test i ∩ I.test j ∈ range I.test

theorem numbers_mask {A : Set ℕ} (nz : 0 ∉ A) : numbers (mask A) = A := by
  ext i
  by_cases h : i = 0
  · simp [h,numbers,nz]
  change (i ≠ 0 ∧ encode (Words.decode i) ∈ A) ↔ _
  rw [encode_decode h,and_iff_right h]

theorem numbers_eq {A : Set ℕ} : numbers (mask A) = A \ {0} := by
  have eq : mask A = mask (A \ {0}) := mask_eq.mpr fun n hn =>
    ⟨fun e => ⟨e,hn⟩,And.left⟩
  rw [eq]
  exact numbers_mask (fun x => x.2 rfl)

theorem encode_nz (s : Word) : encode s ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (lo_lt_encode s))

theorem listed_record (S : Solution I) (i) : listed (record S) i = numbers (I.test i) := by
  simp [listed,record,fields]

theorem labels_record (S : Solution I) : labels (record S) = S.y := by
  funext i
  simp [labels,record,fields]

theorem triangle_record (S : Solution I) : triangle (record S) = entries S.w := by
  funext i j
  simp [triangle,record,fields,entries]

theorem source_record (S : Solution I) : source (record S) = I.X := by
  simp [source,record,fields]

theorem listed_compl (z : V) (i) : mask ((listed z i)ᶜ) = (mask (listed z i))ᶜ := rfl

theorem valid_record (M : Set V) (S : Solution I) (br : BooleanRange I) :
    Valid M (record S) := by
  have ord : Ordered S.w := by
    intro i j k m ij jk km
    rw [(S.ends _ _ ij).2,(S.ends _ _ km).1]
    exact S.inc jk
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · unfold reprint
    simp only [labels_record,listed_record,flag_eq,source_record,triangle_record]
    rfl
  · intro i
    rw [listed_record]
    exact fun e => e.1 rfl
  · rw [triangle_record]
    exact fun _ _ => encode_nz _
  · intro i
    obtain ⟨j,e⟩ := I.comp i
    exact ⟨j,by rw [listed_eq,listed_compl,listed_eq,e]⟩
  · intro i n hn
    obtain ⟨j,e⟩ := I.sect i (Words.decode n)
    exact ⟨j,by rw [listed_eq,mask_section_at _ hn,listed_eq,e]⟩
  · intro i j
    obtain ⟨k,e⟩ := br i j
    refine ⟨k,?_⟩
    change _ = mask (listed (record S) i) ∩ mask (listed (record S) j)
    rw [listed_eq,listed_eq,listed_eq,e]
  · rw [labels_record,source_record]
    exact S.inside
  · rw [labels_record,triangle_record]
    intro i j ij
    rw [entries,low_encode,high_encode]
    exact ⟨S.inc ij,S.ends _ _ ij⟩
  · intro i t p k ki
    rw [triangle_record] at p
    obtain ⟨j,ls,ok,_,rfl⟩ := ord.write p
    rw [flag_eq]
    change assemble S.w i j ls ∈ mask (listed (record S) k) ↔ _
    rw [listed_eq]
    have e := S.tests i j ls ok k ki
    cases hb : S.bit k <;> simp [hb,signed] at e <;> simp [e]

theorem Valid.solution (h : TransitiveZF M) (d : Valid M z) :
    ∃ I : Instance, ∃ S : Solution I, BooleanRange I ∧ record S = z := by
  obtain ⟨repr,⟨nz,nw⟩,⟨comp,sect,inter⟩,⟨inside,hd⟩,checks⟩ := d
  let y := labels z
  have sm : StrictMono y := fun _ _ e => (hd _ _ e).1
  have inf := (infinite_range_of_injective sm.injective).mono (range_subset_iff.mpr inside)
  let I : Instance := {
    X := source z
    inf := inf
    test := fun i => mask (listed z i)
    comp := comp
    sect := by
      intro i s
      rw [section_mask]
      exact sect i _ (encode_nz s) }
  let w (i j) := Words.decode (triangle z i j)
  have eq : entries w = triangle z :=
    funext fun i => funext fun j => encode_decode (nw i j)
  have ends (i j) (ij : i < j) : lo (w i j) = y i ∧ hi (w i j) = y j := by
    rw [← low_encode,← high_encode,show encode (w i j) = _ from encode_decode (nw i j)]
    exact (hd _ _ ij).2
  have ord : Ordered w := by
    intro i j k m ij jk km
    rw [(ends _ _ ij).2,(ends _ _ km).1]
    exact sm jk
  let S : Solution I := {
    y := y
    inc := sm
    inside := inside
    w := w
    ends := ends
    bit := fun i => Decidable.decide (flag z i)
    tests := by
      intro i j ls ok k ki
      have p := (ord.read h ok).2
      rw [eq] at p
      have e := checks _ _ p k ki
      by_cases he : flag z k
      · rw [signed,ite_eq_left (decide_eq_true he)]
        exact e.mpr he
      · rw [signed,ite_eq_right (mt of_decide_eq_true he)]
        exact fun mem => he (e.mp mem) }
  refine ⟨I,S,inter,?_⟩
  apply Eq.trans _ repr.symm
  change bundle (real (range y)) (omegaGraph fun i => real (numbers (mask (listed z i))))
    (real {i | Decidable.decide (flag z i) = true}) (real (source z))
    (omegaGraph fun i => nat (y i))
    (omegaGraph fun i => omegaGraph fun j => nat (entries w i j)) = _
  simp only [eq,decide_eq_true_eq,numbers_mask (nz _),reprint,y]

end Idempotent_Ultrafilters.Universe.Arrays
