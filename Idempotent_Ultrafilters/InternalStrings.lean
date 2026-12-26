module

public import Idempotent_Ultrafilters.InternalCodes

/-!
# Dense requirements with internal witnesses

An initial segment is a list of bits, with true denoting membership.
The witness for the intersection of a coded family of dense open sets
is itself coded in the same domain.
-/

@[expose] public section

open Set

namespace Idempotent_Ultrafilters.Higher.Internal

abbrev Word := List Bool
abbrev Region := Word → Prop

def Ext (p q : Word) : Prop :=
  p.length ≤ q.length ∧ ∀ i < p.length, p.getI i = q.getI i

def Along (p : Word) (X : Set ℕ) : Prop :=
  ∀ i < p.length, p.getI i = true ↔ i ∈ X

def Hits (X : Set ℕ) (E : Region) : Prop := ∃ p, Along p X ∧ E p

def Up (E : Region) : Prop := ∀ ⦃p q⦄, Ext p q → E p → E q
def Dense (E : Region) : Prop := ∀ p, ∃ q, Ext p q ∧ E q

variable {p q r : Word} {X : Set ℕ} {D : Domain}

theorem Ext.refl (p : Word) : Ext p p := ⟨le_rfl, fun _ _ => rfl⟩

theorem Ext.trans (h : Ext p q) (g : Ext q r) : Ext p r :=
  ⟨le_trans h.1 g.1, fun i hi => (h.2 i hi).trans (g.2 i (lt_of_lt_of_le hi h.1))⟩

theorem Along.compare (h : Along p X) (g : Along q X) (hl : p.length ≤ q.length) :
    Ext p q := by
  refine ⟨hl, fun i hi => ?_⟩
  exact Bool.eq_iff_iff.mpr ((h i hi).trans (g i (lt_of_lt_of_le hi hl)).symm)

theorem extend (p : Word) (n : ℕ) : ∃ q, Ext p q ∧ n < q.length := by
  let q := p ++ List.replicate (n+1) false
  have e : q.length = p.length + (n+1) := by simp [q]
  refine ⟨q, ⟨by omega, ?_⟩, by omega⟩
  intro i hi
  rw [List.getI_eq_getElem p hi, List.getI_eq_getElem q (by omega)]
  exact (List.getElem_append_left hi).symm

/-- Complement only coordinates at or above the indicated bound. -/
def flip (k : ℕ) (p : Word) : Word :=
  (List.range p.length).map (fun i => if i < k then p.getI i else !(p.getI i))

@[simp] theorem flip_length (k : ℕ) (p : Word) : (flip k p).length = p.length :=
  by simp [flip]

theorem flip_bit (k : ℕ) (i : ℕ) (hi : i < p.length) :
    (flip k p).getI i = if i < k then p.getI i else !(p.getI i) := by
  rw [List.getI_eq_getElem (flip k p) (by simpa using hi)]
  simp [flip]

theorem flip_twice (k : ℕ) (p : Word) : flip k (flip k p) = p := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [← List.getI_eq_getElem _ hi, ← List.getI_eq_getElem _ hi',
    flip_bit _ _ (by simpa using hi'), flip_bit _ _ hi']
  split <;> simp

theorem Ext.flip (h : Ext p q) (k : ℕ) : Ext (flip k p) (flip k q) := by
  refine ⟨by simpa using h.1, fun i hi => ?_⟩
  rw [flip_length] at hi
  rw [flip_bit k i hi, flip_bit k i (lt_of_lt_of_le hi h.1), h.2 i hi]

theorem flip_primrec (k : ℕ) : Primrec (flip k) := by
  have hv : Primrec (fun a : Word × ℕ => a.1.getI a.2) :=
    Primrec.list_getI.comp Primrec.fst Primrec.snd
  exact Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const k))
      hv ((Primrec.dom_bool not).comp hv)).to₂

theorem joint_dense {E : Region} (hu : Up E) (hd : Dense E) (k : ℕ) :
    Dense (fun p => E p ∧ E (flip k p)) := by
  intro p
  obtain ⟨q, hpq, hq⟩ := hd p
  obtain ⟨r, hqr, hr⟩ := hd (flip k q)
  have h : Ext q (flip k r) := by simpa only [flip_twice] using hqr.flip k
  exact ⟨flip k r, hpq.trans h, hu h hq, by rw [flip_twice]; exact hr⟩

theorem coded_ext {α : Type} [Primcodable α] (H : Comprehension D)
    {a b : α → Word} (ha : Primrec a) (hb : Primrec b) :
    Coded D (fun t => Ext (a t) (b t)) := by
  exact (H.le (Primrec.list_length.comp ha) (Primrec.list_length.comp hb)).conj
    (H.all ((H.lt Primrec.snd ((Primrec.list_length.comp ha).comp Primrec.fst)).imp
      (H.eq (Primrec.list_getI.comp (ha.comp Primrec.fst) Primrec.snd)
        (Primrec.list_getI.comp (hb.comp Primrec.fst) Primrec.snd))))

theorem meet (H : Comprehension D) (a : Word) (E : ℕ → Region)
    (hc : Coded D (fun z : ℕ × Word => E z.1 z.2))
    (hd : ∀ i, Dense (E i)) :
    ∃ X : Set ℕ, Coded D (· ∈ X) ∧ Along a X ∧ ∀ i, Hits X (E i) := by
  let R := fun z : (ℕ × Word) × Word =>
    Ext z.1.2 z.2 ∧ z.1.2.length < z.2.length ∧ E z.1.1 z.2
  have cr : Coded D R := by
    have g : Primrec (fun z : (ℕ × Word) × Word => z.1.2) := Primrec.snd.comp Primrec.fst
    exact (coded_ext H g Primrec.snd).conj
      ((H.lt (Primrec.list_length.comp g) (Primrec.list_length.comp Primrec.snd)).conj
        (H.map hc ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))
  have ht (x : ℕ × Word) : ∃ y, R (x,y) := by
    obtain ⟨q, hq, hg⟩ := extend x.2 x.2.length
    obtain ⟨r, hr, he⟩ := hd x.1 q
    exact ⟨r, hq.trans hr, lt_of_lt_of_le hg hr.1, he⟩
  obtain ⟨f, hf, cf⟩ := H.least cr ht
  obtain ⟨u, h0, hs, cu⟩ := H.iterate a f cf
  have grow (i : ℕ) : Ext (u i) (u (i+1)) ∧ (u i).length < (u (i+1)).length ∧
      E i (u (i+1)) := by
    rw [hs]
    exact hf (i,u i)
  have inc (i j : ℕ) (h : i ≤ j) : Ext (u i) (u j) := by
    induction h with
    | refl => exact Ext.refl _
    | @step j _ ih => exact ih.trans (grow j).1
  have len (i : ℕ) : i ≤ (u i).length := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact lt_of_le_of_lt ih (grow i).2.1
  let X := {i | (u (i+1)).getI i = true}
  have hx (n : ℕ) : Along (u n) X := by
    intro i hi
    have e : (u n).getI i = (u (i+1)).getI i := by
      rcases le_total n (i+1) with h|h
      · exact (inc _ _ h).2 i hi
      · exact ((inc _ _ h).2 i (len (i+1))).symm
    rw [e]
    rfl
  refine ⟨X, ?_, h0 ▸ hx 0, fun i => ⟨u (i+1), hx _, (grow i).2.2⟩⟩
  have g : Coded D (fun z : ℕ × Word => u (z.1+1) = z.2) :=
    H.map cu ((Primrec.succ.comp Primrec.fst).pair Primrec.snd)
  have h := H.project (g.conj (H.eq (Primrec.list_getI.comp Primrec.snd Primrec.fst)
    (Primrec.const true)))
  exact h.of_iff fun i => by simp [X]

end Idempotent_Ultrafilters.Higher.Internal
